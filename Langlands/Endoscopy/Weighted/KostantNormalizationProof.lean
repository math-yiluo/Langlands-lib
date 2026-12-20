import Langlands.Endoscopy.Weighted.KostantNormalization
import Langlands.Endoscopy.Weighted.OrdinaryVariationProof
import Langlands.Ngo.ToralWeylFreeProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.ToralStabilizerWeyl
import Langlands.Endoscopy.Weighted.KostantPinningProof
import Langlands.Endoscopy.Weighted.KostantCorrectionProof

/-! # Absolute ordinary-class factors with a Kostant base point -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo
open LocalDuality StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w t

section WeylOrbit

variable {k : Type u} [Field k] {X : Type v} [AddCommGroup X] {I : Type w} {Y : Type t}
  [AddCommGroup Y] (P : RootDatum I X Y)

/-- Two `k`-points of the split toral algebra with the same values on the
Weyl invariants differ by a Weyl element. -/
theorem exists_weyl_of_invariants [Finite P.weylGroup]
    {x x' : toralAlgebra k X →ₐ[k] k}
    (h : x'.comp (toralInvariants k P).val = x.comp (toralInvariants k P).val) :
    ∃ w : P.weylGroup, x' = x.comp (toralAction k P w) := by
  classical
  let := Fintype.ofFinite P.weylGroup
  by_contra hne
  push Not at hne
  have hnot : ¬ ((RingHom.ker x' : Set (toralAlgebra k X)) ⊆
      ⋃ w ∈ ((Finset.univ : Finset P.weylGroup) : Set P.weylGroup),
        (RingHom.ker (x.comp (toralAction k P w)) : Set (toralAlgebra k X))) := by
    rw [Ideal.subset_union_prime 1 1 (fun w _ _ _ => RingHom.ker_isPrime _)]
    rintro ⟨w, -, hw⟩
    apply hne w
    refine AlgHom.ext fun a => ?_
    have ha : a - algebraMap k _ (x' a) ∈ RingHom.ker x' := by
      rw [RingHom.mem_ker]
      simp
    have hb := RingHom.mem_ker.mp (hw ha)
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at hb
    exact hb.symm
  rw [Set.not_subset] at hnot
  obtain ⟨f, hf, hfw⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    RingHom.mem_ker, not_exists] at hfw
  have hf0 : x' f = 0 := RingHom.mem_ker.mp hf
  let N : toralAlgebra k X := ∏ w : P.weylGroup, toralAction k P w f
  have hN : N ∈ toralInvariants k P := by
    intro v
    change toralAction k P v (∏ w : P.weylGroup, toralAction k P w f) = _
    rw [map_prod]
    have hv : ∀ w : P.weylGroup,
        toralAction k P v (toralAction k P w f) = toralAction k P (v * w) f := by
      intro w
      rw [map_mul, AlgHom.mul_apply]
    simp only [hv]
    exact Fintype.prod_equiv (Equiv.mulLeft v) _ _ (fun _ => rfl)
  have hval := DFunLike.congr_fun h ⟨N, hN⟩
  change x' N = x N at hval
  have h1 : x' N = 0 := by
    change x' (∏ w : P.weylGroup, toralAction k P w f) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ 1)
    rw [map_one, AlgHom.one_apply, hf0]
  have h2 : x N ≠ 0 := by
    change x (∏ w : P.weylGroup, toralAction k P w f) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hfw w
  exact h2 (hval ▸ h1)

end WeylOrbit

section Cartan

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

set_option backward.isDefEq.respectTransparency false in
/-- On a regular point, a Weyl element fixing the coordinates is trivial. -/
theorem weyl_eq_one_of_regular (hc : GoodCharacteristic k p.base)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k}
    (hreg : ∀ i : p.rootIndex, x (toralLinear k (p.rootDatum.root i)) ≠ 0)
    (w : p.rootDatum.weylGroup) (h : x.comp (toralAction k p.rootDatum w) = x) : w = 1 := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := p.isSplitTorus
  let eT : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eX : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr eT).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let eY : cocharacterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr eT).trans (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice p.torus) := Module.Free.of_equiv eX.symm
  let : Module.Finite ℤ (characterLattice p.torus) := Module.Finite.equiv eX.symm
  let : Module.Free ℤ (cocharacterLattice p.torus) := Module.Free.of_equiv eY.symm
  let : Module.Finite ℤ (cocharacterLattice p.torus) := Module.Finite.equiv eY.symm
  let : p.rootDatum.IsReduced := p.isReduced
  by_contra hn
  obtain ⟨i, hi⟩ := toralWeylFree k p.rootIndex _ _ p.rootDatum p.base hc w hn
  have hle : Ideal.span (Set.range fun a => toralAction k p.rootDatum w a - a) ≤
      RingHom.ker x := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change x (toralAction k p.rootDatum w a - a) = 0
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h a
  exact hreg i (RingHom.mem_ker.mp (hle hi))

/-- Regular Cartan points with the same vector have the same coordinates. -/
theorem RegularCartan.x_eq_of_vector_eq {z₁ z₂ : RegularCartan p}
    (h : z₁.vector = z₂.vector) : z₁.x = z₂.x := by
  have : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  have hξ : z₁.ξ = z₂.ξ := by
    apply Subtype.ext
    apply (cancel_mono p.inclusion.hom.hom).mp
    exact congrArg (fun v : Additive (lieKernel G k) => v.toMul.val) h
  have h₂ := z₂.tangent
  rw [← hξ] at h₂
  exact IsToralTangent.unique z₁.tangent h₂

/-- The Weyl element of a Cartan translate of a regular point is unique. -/
theorem IsCartanTranslate.unique (hc : GoodCharacteristic k p.base) {z : RegularCartan p}
    {w w' : p.rootDatum.weylGroup} {H : Additive (lieKernel G k)}
    (hw : IsCartanTranslate z w H) (hw' : IsCartanTranslate z w' H) : w = w' := by
  obtain ⟨z₁, hx₁, rfl⟩ := hw
  obtain ⟨z₂, hx₂, h⟩ := hw'
  have hx : z.x.comp (toralAction k p.rootDatum w) = z.x.comp (toralAction k p.rootDatum w') := by
    rw [← hx₁, ← hx₂]
    exact RegularCartan.x_eq_of_vector_eq h
  have hone : w * w'⁻¹ = 1 := by
    apply weyl_eq_one_of_regular hc z.regular
    refine AlgHom.ext fun a => ?_
    have ha := DFunLike.congr_fun hx (toralAction k p.rootDatum w'⁻¹ a)
    simp only [AlgHom.comp_apply] at ha ⊢
    rw [map_mul, AlgHom.mul_apply, ha, ← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      AlgHom.one_apply]
  exact mul_inv_eq_one.mp hone

end Cartan

/-- The normalization follows from the existence of aligned root maps and
the Weyl transition formula for normalized Kostant lifts. -/
theorem kostantNormalization_of (pin : KostantPinningStatement.{u})
    (corr : KostantCorrectionStatement.{u, t}) : KostantNormalizationStatement.{u, v, w} := by
  intro F K _ _ _ _ _ _ _ T hT G _ p hgood B _ _ X _ _ _ Y h e he z D hY
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨c, hc, -⟩, hall⟩ := pin K G p hgood
    exact ⟨c, hc, (hall c hc).2.1⟩
  intro c hc r
  obtain ⟨C₀, ⟨hC₀, u, hu, v, hv, huv⟩, hcorr⟩ :=
    corr K G p hgood c hc r z (D.lie Y.val) hY
  set Z : X := D.lie.symm z.vector with hZ
  let C : B := D.group.symm C₀
  have hCZ : C • Z = Y.val := by
    apply D.lie.injective
    rw [D.act, MulEquiv.apply_symm_apply, hZ, Equiv.apply_symm_apply]
    exact hC₀
  let m : Cocycle (K ≃ₐ[F] K) B := ⟨fun σ => C⁻¹ * (σ • C), fun σ τ => by
    simp only [mul_smul, smul_mul', smul_inv']
    group⟩
  have hm : IsLocallyConstant m.val := (h C).comp (fun b => C⁻¹ * b)
  have hYfix : ∀ σ : K ≃ₐ[F] K, σ • Y.val = Y.val := fun σ => Y.property σ
  have hσC : ∀ σ : K ≃ₐ[F] K, (σ • C) • (σ • Z) = Y.val := by
    intro σ
    rw [← smul_distrib_smul, hCZ, hYfix]
  have hfix : ∀ σ, m.val σ • (σ • Z) = Z := by
    intro σ
    change (C⁻¹ * (σ • C)) • (σ • Z) = Z
    rw [mul_smul, hσC, ← hCZ, inv_smul_smul]
  refine ⟨m, hm, ?_, C, hCZ, fun σ => rfl, ?_⟩
  · -- the pinned correction
    intro σ
    have hlift : IsNormalizedKostantLift p (D.lie (σ • Z)) (D.lie Y.val) (D.group (σ • C)) := by
      refine ⟨?_, ?_⟩
      · rw [← D.act, hσC]
      · have hCuv : C = D.group.symm u * D.group.symm v := by
          change D.group.symm C₀ = _
          rw [huv, map_mul]
        refine ⟨D.group (σ • D.group.symm u), D.plus σ _ (by simpa using hu),
          D.group (σ • D.group.symm v), D.minus σ _ (by simpa using hv), ?_⟩
        rw [hCuv, smul_mul', map_mul]
    have htr : ∀ w, IsCartanTranslate z w (D.lie (σ • Z)) →
        (∃ L, IsReducedSimpleWord p w L) ∧
          ∀ L, IsReducedSimpleWord p w L → D.group (m.val σ) = r.correction z w L := by
      intro w hw
      obtain ⟨hL, hall⟩ := hcorr w
      refine ⟨hL, fun L hLw => ?_⟩
      have := (hall L hLw).1 _ hw _ hlift
      change D.group (C⁻¹ * (σ • C)) = _
      rw [map_mul, map_inv, MulEquiv.apply_symm_apply]
      exact this
    refine ⟨?_, htr⟩
    obtain ⟨z', hz', hinv⟩ := D.stable σ
    have : Finite p.rootDatum.weylGroup := finite_weylGroup p.rootDatum
    obtain ⟨w, hw⟩ := exists_weyl_of_invariants p.rootDatum hinv
    exact ⟨w, ⟨z', hw, hz'⟩, fun w' hw' => IsCartanTranslate.unique hgood hw' ⟨z', hw, hz'⟩⟩
  · -- the ordinary classes
    intro a ha
    obtain ⟨⟨d₀, -, -⟩, hOV⟩ := Weighted.ordinaryVariation.{u, v, w} F K T hT
    have key := fun d κ => ((hOV d κ).2 B X Y h e he).2 m hm Z a ha hfix
    have hC : ∃ C' : B, C' • Z = Y.val ∧ ∀ σ, m.val σ = C'⁻¹ * (σ • C') :=
      ⟨C, hCZ, fun σ => rfl⟩
    obtain ⟨⟨δ₀, hδ₀, -⟩, hall₀⟩ := key d₀ 1
    have hδ₀1 : δ₀ = 1 := ((hall₀ δ₀ hδ₀).1 hC).1
    refine ⟨fun δ => ⟨fun hδ => ((hall₀ δ hδ).1 hC).1, ?_⟩, ?_⟩
    · rintro rfl
      rw [← hδ₀1]
      exact hδ₀
    intro b g hg
    refine ⟨((hall₀ δ₀ hδ₀).2 b g hg).1, fun δ hδ => ⟨?_, ?_⟩⟩
    · have := (((hall₀ δ₀ hδ₀).2 b g hg).2 δ hδ).1
      rwa [hδ₀1, inv_one, mul_one] at this
    · intro d _ κ
      obtain ⟨⟨δ₁, hδ₁, -⟩, hall₁⟩ := key d κ
      have h1 : δ₁ = 1 := ((hall₁ δ₁ hδ₁).1 hC).1
      have := (((hall₁ δ₁ hδ₁).2 b g hg).2 δ hδ).2
      rw [h1, map_one, inv_one, map_one, div_one] at this
      exact this

/-- Absolute ordinary factors at a rational Kostant value in split
coordinates. -/
theorem kostantNormalization : KostantNormalizationStatement.{u, v, w} :=
  kostantNormalization_of kostantPinning kostantCorrection.{u, 0}

end Langlands.Endoscopy.Weighted
