import Langlands.Stabilization.Elliptic.GaloisTriple
import Langlands.Stabilization.Elliptic.InnerRealizationDual

/-! # Comparison of elliptic triples over isomorphic extension data -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ## Conjugation by matrices in `GL_n(ℂ) × W` -/

section Conjugation

variable {n : ℕ} {W : Type} [Group W]

theorem inl_conj (x a : ComplexGL n) (σ : W) :
    MonoidHom.inl (ComplexGL n) W x * (a, σ) * (MonoidHom.inl (ComplexGL n) W x)⁻¹ =
      (x * a * x⁻¹, σ) :=
  Prod.ext (by simp only [Prod.fst_mul, Prod.fst_inv, MonoidHom.inl_apply])
    (by simp only [Prod.snd_mul, Prod.snd_inv, MonoidHom.inl_apply, inv_one, mul_one, one_mul])

theorem mem_inv_conj_smul (K : Subgroup (ComplexGL n × W)) (x a : ComplexGL n) (σ : W) :
    (a, σ) ∈ (ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x))⁻¹ • K ↔
      (x * a * x⁻¹, σ) ∈ K := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ConjAct.toConjAct_smul, inl_conj]

theorem conj_mem_of_smul_eq {P Q : Subgroup (ComplexGL n × W)} {x : ComplexGL n}
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • P = Q) {a : ComplexGL n}
    {σ : W} (ha : (a, σ) ∈ P) : (x * a * x⁻¹, σ) ∈ Q := by
  have h := Subgroup.smul_mem_pointwise_smul (a, σ)
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x)) P ha
  rw [hx, ConjAct.toConjAct_smul, inl_conj] at h
  exact h

theorem conj_mem_iff_of_smul_eq {P Q : Subgroup (ComplexGL n × W)} {x : ComplexGL n}
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • P = Q) (a : ComplexGL n)
    (σ : W) : (x * a * x⁻¹, σ) ∈ Q ↔ (a, σ) ∈ P := by
  constructor
  · intro h
    have hx' : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x⁻¹) • Q = P := by
      rw [← hx, map_inv, map_inv, inv_smul_smul]
    have h' := conj_mem_of_smul_eq hx' h
    have e : x⁻¹ * (x * a * x⁻¹) * x⁻¹⁻¹ = a := by group
    rwa [e] at h'
  · exact conj_mem_of_smul_eq hx

/-- If conjugation by each of `(x, 1)` and `(x', 1)` carries `P` onto `Q`, then
conjugation by `(x' * x⁻¹, 1)` preserves `Q`. -/
theorem conj_mul_inv_smul_eq {P Q : Subgroup (ComplexGL n × W)} {x x' : ComplexGL n}
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • P = Q)
    (hx' : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x') • P = Q) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W (x' * x⁻¹)) • Q = Q := by
  rw [map_mul, map_mul, mul_smul, map_inv, map_inv]
  conv_lhs => rw [← hx]
  rw [inv_smul_smul, hx']

end Conjugation

/-- If `x s x⁻¹ = z t` and `x' s x'⁻¹ = z' t` with `z` commuting with `x' x⁻¹`, then
`x' x⁻¹` conjugates `t` to `z⁻¹ z' t`. -/
theorem mul_inv_conj_eq_of_conj {G : Type*} [Group G] {x x' z z' s t : G}
    (hw : x' * x⁻¹ * z = z * (x' * x⁻¹)) (hxs : x * s * x⁻¹ = z * t)
    (hxs' : x' * s * x'⁻¹ = z' * t) :
    x' * x⁻¹ * t * (x' * x⁻¹)⁻¹ = z⁻¹ * z' * t := by
  have hs : s = x⁻¹ * (z * t) * x := by rw [← hxs]; group
  have key : z' * t = z * (x' * x⁻¹ * t * (x' * x⁻¹)⁻¹) := by
    rw [← hxs', hs]
    calc x' * (x⁻¹ * (z * t) * x) * x'⁻¹
        = (x' * x⁻¹ * z) * t * (x' * x⁻¹)⁻¹ := by group
      _ = (z * (x' * x⁻¹)) * t * (x' * x⁻¹)⁻¹ := by rw [hw]
      _ = z * (x' * x⁻¹ * t * (x' * x⁻¹)⁻¹) := by group
  rw [mul_assoc z⁻¹ z' t, key]
  group


variable {F : Type} [Field F]

/-! ## Transport of dual models -/

/-- A dual model in a matrix L-group gives one with the same torus embeddings in a second matrix
L-group of the same degree with the same dual group, provided the second is closed with a
continuous homomorphic section and each element of the first acts on the dual group as an
element of the second over the same Galois element, up to the dual group. -/
def DualModel.transport {H : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    {𝒢₁ 𝒢₂ : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F))}
    {c₁ : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (𝒢₁ : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))}
    {c₂ : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (𝒢₂ : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))}
    (M : DualModel F H ⟨n, 𝒢₁, c₁⟩)
    (hdual : (⟨n, 𝒢₂, c₂⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual =
      (⟨n, 𝒢₁, c₁⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual)
    (hclosed : IsClosed (𝒢₂ : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))
    (hsec : ∃ s : Gal(AlgebraicClosure F/F) →* ComplexGL n,
      Continuous s ∧ ∀ σ, (s σ, σ) ∈ 𝒢₂)
    (hlift : ∀ p ∈ 𝒢₁, ∃ g : ComplexGL n, (g, p.2) ∈ 𝒢₂ ∧
      ∃ h ∈ (⟨n, 𝒢₁, c₁⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual,
        ∀ y ∈ (⟨n, 𝒢₁, c₁⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual,
          p.1 * y * p.1⁻¹ = (g * h) * y * (g * h)⁻¹) :
    DualModel F H ⟨n, 𝒢₂, c₂⟩ where
  closed := hclosed
  section_exists := hsec
  algebraic := by
    unfold MatrixLGroup.Algebraic
    rw [hdual]
    exact M.algebraic
  reductive := by
    rw [hdual]
    exact M.reductive
  embed := M.embed
  isDual a := by
    have hM := M.isDual a
    unfold IsDualEmbedding IsDualRoot at hM ⊢
    rw [hdual]
    refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, fun σ => ?_⟩
    obtain ⟨g, hg, hgj⟩ := hM.2.2.2.2.2 σ
    obtain ⟨g', hg', h, hh, hgh⟩ := hlift (g, σ) hg
    refine ⟨g' * h, ?_, fun z => ?_⟩
    · have hh' : (h, (1 : Gal(AlgebraicClosure F/F))) ∈ 𝒢₂ := by
        have : h ∈ (⟨n, 𝒢₂, c₂⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual := by
          rw [hdual]
          exact hh
        exact this
      have hm := 𝒢₂.mul_mem hg' hh'
      simpa using hm
    · have hz := hgh _ (hM.2.1 ⟨z, rfl⟩)
      dsimp only at hz
      rw [← hz]
      exact hgj z
  compare a b e := by
    rw [hdual]
    exact M.compare a b e

variable [NumberField F]

/-! ## Realization of isomorphisms of data -/

namespace GaloisEllipticTriple

variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

theorem mem_galoisGroup_one (A : GaloisEllipticTriple F L) (g : ComplexGL L.n) :
    (g, (1 : Gal(AlgebraicClosure F/F))) ∈ A.galoisGroup ↔ g ∈ A.D.dual := by
  rw [← A.dual_eq]
  exact Iff.rfl

/-- Conjugation by `x` carries the dual group of one datum onto that of an isomorphic datum. -/
theorem conj_mem_dual_iff (A B : GaloisEllipticTriple F L) {x : ComplexGL L.n}
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x) •
      A.D.group = B.D.group) (g : ComplexGL L.n) :
    x * g * x⁻¹ ∈ B.D.dual ↔ g ∈ A.D.dual :=
  conj_mem_iff_of_smul_eq hx g 1

/-- Each element of `ᴸH_A` acts on `Ĥ_A`, up to `Ĥ_A`, as the conjugate by `x⁻¹` of an element
of `ᴸH_B` over the same Galois element. -/
theorem exists_conj_lift (A B : GaloisEllipticTriple F L) {x : ComplexGL L.n}
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x) •
      A.D.group = B.D.group) (p : ComplexGL L.n × Gal(AlgebraicClosure F/F))
    (hp : p ∈ A.galoisGroup) :
    ∃ g : ComplexGL L.n, (x * g * x⁻¹, p.2) ∈ B.galoisGroup ∧ ∃ h ∈ A.D.dual,
      ∀ y ∈ A.D.dual, p.1 * y * p.1⁻¹ = (g * h) * y * (g * h)⁻¹ := by
  obtain ⟨p1, σ⟩ := p
  obtain ⟨a, ha⟩ := A.D.onto σ
  obtain ⟨gA, hgA, hA, hhA, hAa⟩ := A.outer (a, σ) ha
  dsimp only at hAa hgA
  have hk : gA⁻¹ * p1 ∈ A.D.dual := by
    rw [← A.mem_galoisGroup_one]
    have hm := A.galoisGroup.mul_mem (A.galoisGroup.inv_mem hgA) hp
    simpa using hm
  have haB : (x * a * x⁻¹, σ) ∈ B.D.group := conj_mem_of_smul_eq hx ha
  obtain ⟨gB, hgB, hB, hhB, hBa⟩ := B.outer (x * a * x⁻¹, σ) haB
  dsimp only at hBa hgB
  have hBA : x⁻¹ * hB * x ∈ A.D.dual := by
    rw [← A.conj_mem_dual_iff B hx]
    have e : x * (x⁻¹ * hB * x) * x⁻¹ = hB := by group
    rw [e]
    exact hhB
  refine ⟨x⁻¹ * gB * x, ?_, (x⁻¹ * hB * x) * hA⁻¹ * (gA⁻¹ * p1),
    A.D.dual.mul_mem (A.D.dual.mul_mem hBA (A.D.dual.inv_mem hhA)) hk, fun y hy => ?_⟩
  · have e : x * (x⁻¹ * gB * x) * x⁻¹ = gB := by group
    rw [e]
    exact hgB
  · have hy1 : gA⁻¹ * p1 * y * (gA⁻¹ * p1)⁻¹ ∈ A.D.dual :=
      A.D.dual.mul_mem (A.D.dual.mul_mem hk hy) (A.D.dual.inv_mem hk)
    have hy2 : hA⁻¹ * (gA⁻¹ * p1 * y * (gA⁻¹ * p1)⁻¹) * hA ∈ A.D.dual :=
      A.D.dual.mul_mem (A.D.dual.mul_mem (A.D.dual.inv_mem hhA) hy1) hhA
    have e1 := hAa _ hy2
    have hy3 : x * (hA⁻¹ * (gA⁻¹ * p1 * y * (gA⁻¹ * p1)⁻¹) * hA) * x⁻¹ ∈ B.D.dual :=
      (A.conj_mem_dual_iff B hx _).mpr hy2
    have e2 := hBa _ hy3
    calc p1 * y * p1⁻¹
        = gA * hA * (hA⁻¹ * (gA⁻¹ * p1 * y * (gA⁻¹ * p1)⁻¹) * hA) * (gA * hA)⁻¹ := by group
      _ = a * (hA⁻¹ * (gA⁻¹ * p1 * y * (gA⁻¹ * p1)⁻¹) * hA) * a⁻¹ := e1.symm
      _ = x⁻¹ * (x * a * x⁻¹ * (x * (hA⁻¹ * (gA⁻¹ * p1 * y * (gA⁻¹ * p1)⁻¹) * hA) * x⁻¹) *
            (x * a * x⁻¹)⁻¹) * x := by group
      _ = x⁻¹ * (gB * hB * (x * (hA⁻¹ * (gA⁻¹ * p1 * y * (gA⁻¹ * p1)⁻¹) * hA) * x⁻¹) *
            (gB * hB)⁻¹) * x := by rw [e2]
      _ = _ := by group

/-- Every isomorphism of the underlying data is realized by an isomorphism of the triples. -/
theorem exists_realizes (hI2 : DualIsomorphismRealizationStatement)
    (A B : GaloisEllipticTriple F L) (x : ComplexGL L.n)
    (hx : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x) :
    ∃ e, A.Realizes B e x := by
  have hxG := hx.2.1
  have hfib : ∀ g : ComplexGL L.n, (g, (1 : Gal(AlgebraicClosure F/F))) ∈
      (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))⁻¹ •
        B.galoisGroup ↔ (g, (1 : Gal(AlgebraicClosure F/F))) ∈ A.galoisGroup := by
    intro g
    rw [mem_inv_conj_smul, B.mem_galoisGroup_one, A.mem_galoisGroup_one,
      A.conj_mem_dual_iff B hxG]
  have hset : (fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (((ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))⁻¹ •
        B.galoisGroup : Subgroup _) : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) =
      (fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
        (A.galoisGroup : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) :=
    Set.ext hfib
  have hconn : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (((ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))⁻¹ •
        B.galoisGroup : Subgroup _) : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F)))) := by
    rw [hset]
    exact A.connected
  have hdual : (⟨L.n, (ConjAct.toConjAct
      (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))⁻¹ • B.galoisGroup, hconn⟩ :
      MatrixLGroup Gal(AlgebraicClosure F/F)).dual =
      (⟨L.n, A.galoisGroup, A.connected⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual :=
    Subgroup.ext hfib
  have hclosed : IsClosed ((((ConjAct.toConjAct
      (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))⁻¹ • B.galoisGroup :
        Subgroup _)) : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) := by
    have hcont : Continuous (fun p : ComplexGL L.n × Gal(AlgebraicClosure F/F) =>
        MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x * p *
          (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x)⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h := B.model.closed.preimage hcont
    convert h using 1
    ext ⟨g, σ⟩
    rw [SetLike.mem_coe, mem_inv_conj_smul, Set.mem_preimage, inl_conj]
    rfl
  have hsec : ∃ s : Gal(AlgebraicClosure F/F) →* ComplexGL L.n, Continuous s ∧
      ∀ σ, (s σ, σ) ∈ (ConjAct.toConjAct
        (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))⁻¹ • B.galoisGroup := by
    obtain ⟨s, hs, hsm⟩ := B.model.section_exists
    refine ⟨(MulAut.conj x⁻¹).toMonoidHom.comp s,
      (continuous_const.mul hs).mul continuous_const, fun σ => ?_⟩
    rw [mem_inv_conj_smul]
    have e : x * ((MulAut.conj x⁻¹).toMonoidHom.comp s σ) * x⁻¹ = s σ := by
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulAut.conj_apply]
      group
    rw [e]
    exact hsm σ
  have hlift : ∀ p ∈ A.galoisGroup, ∃ g : ComplexGL L.n, (g, p.2) ∈ (ConjAct.toConjAct
        (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))⁻¹ • B.galoisGroup ∧
      ∃ h ∈ (⟨L.n, A.galoisGroup, A.connected⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual,
        ∀ y ∈ (⟨L.n, A.galoisGroup, A.connected⟩ :
          MatrixLGroup Gal(AlgebraicClosure F/F)).dual,
          p.1 * y * p.1⁻¹ = (g * h) * y * (g * h)⁻¹ := by
    intro p hp
    obtain ⟨g, hg, h, hh, hgh⟩ := A.exists_conj_lift B hxG p hp
    refine ⟨g, (mem_inv_conj_smul _ _ _ _).mpr hg, h, ?_, fun y hy => hgh y ?_⟩
    · rw [A.dual_eq]
      exact hh
    · rw [A.dual_eq] at hy
      exact hy
  let M := A.model.transport hdual hclosed hsec hlift
  obtain ⟨e, he⟩ := hI2 A.quasiSplit B.quasiSplit M B.model x (smul_inv_smul _ _)
  refine ⟨e, hx, fun b => ?_⟩
  obtain ⟨c, f, hcf, y, hy, hyz⟩ := he b
  refine ⟨c, f, hcf, y, ?_, hyz⟩
  rw [← B.dual_eq]
  exact hy

/-- Two dual isomorphisms between the same data differ by an automorphism of the target
datum. -/
theorem mul_inv_mem_aut {A B : GaloisEllipticTriple F L} {x x' : ComplexGL L.n}
    (hx : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x)
    (hx' : A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x') :
    x' * x⁻¹ ∈ B.D.aut := by
  obtain ⟨hxd, hxG, z, hz, hxs⟩ := hx
  obtain ⟨hxd', hxG', z', hz', hxs'⟩ := hx'
  have hwd : x' * x⁻¹ ∈ L.dual := L.dual.mul_mem hxd' (L.dual.inv_mem hxd)
  have hw : x' * x⁻¹ * z = z * (x' * x⁻¹) :=
    Subgroup.mem_centralizer_iff.mp hz.2 (x' * x⁻¹) hwd
  exact ⟨hwd, conj_mul_inv_smul_eq hxG hxG', z⁻¹ * z',
    (center L).mul_mem ((center L).inv_mem hz) hz', mul_inv_conj_eq_of_conj hw hxs hxs'⟩

/-- The torus clause of `Realizes`, as a torus realization between the dual models. -/
theorem torusRealization_of_realizes {A B : GaloisEllipticTriple F L} {e : A.H ≅ B.H}
    {x : ComplexGL L.n} (he : A.Realizes B e x) : TorusRealization A.model B.model e x := by
  intro b
  obtain ⟨c, f, hcf, y, hy, hyz⟩ := he.2 b
  refine ⟨c, f, hcf, y, ?_, hyz⟩
  rw [B.dual_eq]
  exact hy

/-- Two realizations differ by an inner automorphism exactly when the dual elements differ by
an element of `outKernel`. -/
theorem innerRelated_iff (hI3 : InnerRealizationDualStatement) (A B : GaloisEllipticTriple F L)
    (e e' : A.H ≅ B.H) (x x' : ComplexGL L.n) (he : A.Realizes B e x)
    (he' : A.Realizes B e' x') :
    A.InnerRelated B e e' ↔ x' * x⁻¹ ∈ B.D.outKernel := by
  have hdx : ∀ y : ComplexGL L.n,
      x * y * x⁻¹ ∈ (⟨L.n, B.galoisGroup, B.connected⟩ :
        MatrixLGroup Gal(AlgebraicClosure F/F)).dual ↔
      y ∈ (⟨L.n, A.galoisGroup, A.connected⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual := by
    intro y
    rw [A.dual_eq, B.dual_eq]
    exact A.conj_mem_dual_iff B he.1.2.1 y
  have hdx' : ∀ y : ComplexGL L.n,
      x' * y * x'⁻¹ ∈ (⟨L.n, B.galoisGroup, B.connected⟩ :
        MatrixLGroup Gal(AlgebraicClosure F/F)).dual ↔
      y ∈ (⟨L.n, A.galoisGroup, A.connected⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual := by
    intro y
    rw [A.dual_eq, B.dual_eq]
    exact A.conj_mem_dual_iff B he'.1.2.1 y
  have hI := hI3 A.quasiSplit B.quasiSplit A.model B.model e e' x x' hdx hdx'
    (torusRealization_of_realizes he) (torusRealization_of_realizes he')
  have haut := mul_inv_mem_aut he.1 he'.1
  rw [B.dual_eq] at hI
  constructor
  · intro hinn
    exact ⟨haut, hI.1 hinn⟩
  · rintro ⟨-, hk⟩
    exact hI.2 hk

end GaloisEllipticTriple

/-! ## The comparison clauses -/

/-- The finiteness and comparison clauses of Kottwitz's elliptic comparison (1984, §§7.1–7.6)
for extension data and the triples over them follow from the finiteness of outer automorphisms
of untwisted data and the realization and inner classes of dual isomorphisms; the existence of
triples is not used. -/
theorem galoisEllipticTriple_comparison (hOut : UntwistedOutFiniteStatement)
    (hI2 : DualIsomorphismRealizationStatement) (hI3 : InnerRealizationDualStatement)
    {G : GroupScheme (Spec (CommRingCat.of F))} {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
    (M0 : DualModel F G L) :
    (∀ D : GaloisEllipticDatum F L, Finite D.D.Out) ∧
    ∀ A B : GaloisEllipticTriple F L,
      (∀ x, A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x → ∃ e, A.Realizes B e x) ∧
      ∀ e e' x x', A.Realizes B e x → A.Realizes B e' x' →
        (A.InnerRelated B e e' ↔ x' * x⁻¹ ∈ B.D.outKernel) :=
  ⟨fun D => (D.D.out_finite hOut M0.algebraic M0.reductive).1,
    fun A B => ⟨fun x hx => A.exists_realizes hI2 B x hx,
      fun e e' x x' he he' => A.innerRelated_iff hI3 B e e' x x' he he'⟩⟩

end Langlands.Stabilization.Elliptic
