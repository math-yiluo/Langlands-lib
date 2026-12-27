import Langlands.Stabilization.Elliptic.GaloisTripleComparisonReduction
import Langlands.Stabilization.Elliptic.InnerRealizationDualProof
import Langlands.Stabilization.Elliptic.DualRealization.Transport

/-! # Realization and inner comparison for two Galois triples -/

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open DualRealization
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace GaloisEllipticTriple

variable {F : Type} [Field F]
local notation "Γ" => Gal(AlgebraicClosure F/F)

private theorem mem_source {n : ℕ} {x : ComplexGL n} {S T : Subgroup (ComplexGL n × Γ)}
    (h : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) Γ x) • S = T)
    (g : ComplexGL n) (σ : Γ) : (x⁻¹ * g * x, σ) ∈ S ↔ (g, σ) ∈ T := by
  rw [mem_conj_iff h]
  simp [mul_assoc]

variable [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
    {A B : GaloisEllipticTriple F L} {x : ComplexGL L.n}

/-- A lift acting as prescribed on a target dual torus can be chosen
in the conjugate of the source L-group. -/
private theorem lift_in_conjugate
    (hx : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x)
    {C : Subgroup (ComplexGL L.n × Γ)}
    (hc : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Γ x) • A.galoisGroup = C)
    (b : Choice F B.H) (σ : Γ) :
    ∃ g : ComplexGL L.n, (g, σ) ∈ C ∧ ∀ z : TorusDualPoints b,
      g * B.model.embed b z * g⁻¹ =
        B.model.embed b (z.comp (torusAction b σ⁻¹).toAddMonoidHom.toMultiplicative) := by
  obtain ⟨d, hd, hdj⟩ := B.exists_lift_embed b σ
  obtain ⟨a, ha, k, hk, hact⟩ :=
    A.outer (x⁻¹ * d * x, σ) ((mem_source hx.2.1 d σ).mpr hd)
  have hk' : (k, (1 : Γ)) ∈ A.galoisGroup := by
    rw [← A.dual_eq] at hk
    exact hk
  refine ⟨x * (a * k) * x⁻¹, (mem_conj_iff hc _ _).mp ?_, fun z => ?_⟩
  · simpa using A.galoisGroup.mul_mem ha hk'
  · let t := B.model.embed b z
    have ht : x⁻¹ * t * x ∈ A.D.dual :=
      (mem_source hx.2.1 t 1).mpr (B.embed_mem_dual b z)
    have he : (x⁻¹ * d * x) * (x⁻¹ * t * x) * (x⁻¹ * d * x)⁻¹ =
        (a * k) * (x⁻¹ * t * x) * (a * k)⁻¹ := hact _ ht
    calc
      _ = x * ((a * k) * (x⁻¹ * t * x) * (a * k)⁻¹) * x⁻¹ := by dsimp [t]; group
      _ = d * t * d⁻¹ := by rw [← he]; group
      _ = _ := hdj z

/-- Keep the target torus embeddings, changing the model's L-group to the
conjugate of the source L-group. The two groups have the same dual. -/
private theorem model_on_conjugate
    (hx : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x)
    {C : Subgroup (ComplexGL L.n × Γ)}
    (hc : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Γ x) • A.galoisGroup = C) :
    ∃ hC : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (C : Set (ComplexGL L.n × Γ))),
      ∃ M : DualModel F B.H ⟨L.n, C, hC⟩,
        M.embed = B.model.embed ∧ (⟨L.n, C, hC⟩ : MatrixLGroup Γ).dual = B.D.dual := by
  have hdual : C.comap (MonoidHom.inl (ComplexGL L.n) Γ) = B.galoisL.dual := by
    apply Subgroup.ext
    intro g
    rw [B.dual_eq]
    change (g, (1 : Γ)) ∈ C ↔ (g, (1 : Γ)) ∈ B.D.group
    rw [← mem_source hc, ← mem_source hx.2.1]
    change x⁻¹ * g * x ∈ A.galoisL.dual ↔ x⁻¹ * g * x ∈ A.D.dual
    rw [A.dual_eq]
  have hC : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (C : Set (ComplexGL L.n × Γ))) := by
    change IsConnected (C.comap (MonoidHom.inl (ComplexGL L.n) Γ) : Set (ComplexGL L.n))
    rw [hdual]
    exact B.connected
  let K : MatrixLGroup Γ := ⟨L.n, C, hC⟩
  have he : K.dual = B.galoisL.dual := hdual
  refine ⟨hC, (show DualModel F B.H K from
    { closed := ?_, section_exists := ?_, algebraic := ?_, reductive := ?_
      embed := B.model.embed, isDual := ?_, compare := ?_ }), rfl, he.trans B.dual_eq⟩
  · let f : ComplexGL L.n × Γ → ComplexGL L.n × Γ := fun t => (x⁻¹ * t.1 * x, t.2)
    have hf : Continuous f :=
      ((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd
    have hset : (K.group : Set (ComplexGL L.n × Γ)) =
        f ⁻¹' (A.galoisGroup : Set (ComplexGL L.n × Γ)) :=
      Set.ext fun t => (mem_source hc t.1 t.2).symm
    rw [hset]
    exact A.model.closed.preimage hf
  · obtain ⟨s, hs, hs'⟩ := A.model.section_exists
    refine ⟨(MulAut.conj x).toMonoidHom.comp s, ?_, fun σ => (mem_conj_iff hc _ _).mp (hs' σ)⟩
    exact (continuous_const.mul hs).mul continuous_const
  · unfold MatrixLGroup.Algebraic
    rw [he]
    exact B.model.algebraic
  · rw [he]
    exact B.model.reductive
  · intro b
    obtain ⟨hi, hr, hd, hz, hp, _⟩ := B.model.isDual b
    refine ⟨hi, by rw [he]; exact hr, hd, by rw [he]; exact hz, ?_, lift_in_conjugate hx hc b⟩
    unfold IsDualRoot
    rw [he]
    exact hp
  · intro a b e
    rw [he]
    exact B.model.compare a b e

/-- Realize the isomorphism in the conjugated model, then read its torus
identities in the original model. -/
theorem realizes_of_dual_isomorphism (h : DualIsomorphismRealizationStatement)
    (hx : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x) :
    ∃ e, A.Realizes B e x := by
  obtain ⟨hC, M, hM, hd⟩ := model_on_conjugate hx rfl
  obtain ⟨e, he⟩ := h A.quasiSplit B.quasiSplit A.model M x rfl
  refine ⟨e, hx, ?_⟩
  unfold TorusRealization at he
  rw [hM, hd] at he
  exact he

private theorem quotient_mem_aut {x' : ComplexGL L.n}
    (hx : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x)
    (hx' : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x') :
    x' * x⁻¹ ∈ B.D.aut := by
  obtain ⟨hx, he, z, hz, hs⟩ := hx
  obtain ⟨hx', he', z', hz', hs'⟩ := hx'
  have hm := L.dual.mul_mem hx' (L.dual.inv_mem hx)
  refine ⟨hm, ?_, z⁻¹ * z', (center L).mul_mem ((center L).inv_mem hz) hz', ?_⟩
  · rw [map_mul, map_mul, mul_smul, map_inv, map_inv, ← he, inv_smul_smul, he', he]
  · have hc : x' * x⁻¹ * z = z * (x' * x⁻¹) := Subgroup.mem_centralizer_iff.mp hz.2 _ hm
    apply mul_left_cancel (a := z)
    calc
      _ = x' * x⁻¹ * (z * B.D.s) * (x' * x⁻¹)⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, ← hc, mul_assoc _ z]
      _ = x' * A.D.s * x'⁻¹ := by rw [← hs]; group
      _ = _ := by rw [hs']; group

private theorem conjugates_duals
    (hx : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x) (y : ComplexGL L.n) :
    x * y * x⁻¹ ∈ B.galoisL.dual ↔ y ∈ A.galoisL.dual := by
  rw [B.dual_eq, A.dual_eq]
  exact (mem_conj_iff hx.2.1 y 1).symm

private theorem realizes_tori {e : A.H ≅ B.H} (he : A.Realizes B e x) :
    TorusRealization A.model B.model e x := by
  unfold TorusRealization
  rw [B.dual_eq]
  exact he.2

/-- The comparison of two realizations uses only the induced isomorphisms
of dual groups, so it applies directly to the original models. -/
theorem innerRelated_iff_mem_outKernel {e e' : A.H ≅ B.H} {x' : ComplexGL L.n}
    (he : A.Realizes B e x) (he' : A.Realizes B e' x') :
    A.InnerRelated B e e' ↔ x' * x⁻¹ ∈ B.D.outKernel := by
  have h := innerRealizationDual A.quasiSplit B.quasiSplit A.model B.model e e' x x'
    (conjugates_duals he.1) (conjugates_duals he'.1) (realizes_tori he) (realizes_tori he')
  rw [B.dual_eq] at h
  exact ⟨fun hi => ⟨quotient_mem_aut he.1 he'.1, h.mp hi⟩, fun hk => h.mpr hk.2⟩

end GaloisEllipticTriple

/-- The comparison clauses for existing triples follow from realization
of isomorphisms of matrix L-groups. -/
theorem galoisTripleComparisonReduction : GaloisTripleComparisonReductionStatement := by
  intro h F _ _ L A B
  exact ⟨fun _ hx => GaloisEllipticTriple.realizes_of_dual_isomorphism h hx,
    fun _ _ _ _ he he' => GaloisEllipticTriple.innerRelated_iff_mem_outKernel he he'⟩

end Langlands.Stabilization.Elliptic
