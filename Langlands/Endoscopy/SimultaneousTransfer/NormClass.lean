import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Uniqueness of the geometric source class of a norm -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme FiniteOrderStableTorusReduction

universe u

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}

/-- Conjugate points in a maximal torus are conjugate by its normalizer.
The adjustment takes place in the neutral component of the second centralizer. -/
private theorem normalizer_conjugator [CharZero K] [IsAlgClosed K]
    [IsAffineHom H.X.hom] [Smooth H.X.hom] {i : T.toGrp ⟶ H} (hi : IsMaximalTorus i)
    (a b : rationalPoints T.toGrp) (g : rationalPoints H)
    (hg : g * rationalPoints.map i a * g⁻¹ = rationalPoints.map i b) :
    ∃ n ∈ normalizerPoints i, n * rationalPoints.map i a * n⁻¹ = rationalPoints.map i b := by
  let s := rationalPoints.map i b
  obtain ⟨C, c, hc, hclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable (H.innerIso s).hom
  have : IsAffineHom C.X.hom := hclosed.isAffineHom
  have : LocallyOfFiniteType C.X.hom := hclosed.locallyOfFiniteType
  have : Smooth C.X.hom := affineCartierSmooth K C inferInstance inferInstance
  let j := identityComponentι C ≫ c
  have hj : IsClosedSubgroup j :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hclosed
  have : ConnectedSpace T.toGrp.X.left := hi.1.connectedSpace
  -- Each maximal torus through s factors as a maximal torus of C⁰.
  have factor (k : T.toGrp ⟶ H) (hk : IsMaximalTorus k) (t : rationalPoints T.toGrp)
      (ht : t ≫ k.hom.hom = s) :
      ∃ f : T.toGrp ⟶ identityComponent C, f ≫ j = k ∧ IsMaximalTorus f := by
    have hfix : k ≫ (H.innerIso s).hom = k := by
      rw [← ht, ← innerIso_hom_comp, innerIso_hom_eq_id_of_comm, Category.id_comp]
    let l := hc.liftOfLE k ((range_le_endomorphismFixedSubgroup_iff _ k).mpr hfix)
    have hl : IdentityComponent.factor C l ≫ j = k := by
      unfold j
      rw [← Category.assoc, IdentityComponent.factor_identityComponentι]
      exact hc.liftOfLE_comp _ _
    exact ⟨_, hl, IsMaximalTorus.of_comp hj (by rwa [hl])⟩
  obtain ⟨f, hf, hfmax⟩ := factor _ (hi.comp_iso (H.innerIso g)) a (by
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_base]
    exact hg)
  obtain ⟨l, hl, hlmax⟩ := factor i hi b rfl
  obtain ⟨p, σ, hp⟩ := maximalTorusConjugacy K (identityComponent C) T T f l hfmax hlmax
  let m := p ≫ j.hom.hom
  refine ⟨m * g, ⟨σ, ?_⟩, ?_⟩
  · change i ≫ (H.innerIso (m * g)).hom = CommGroupScheme.groupHom σ.hom ≫ i
    rw [innerIso_mul_hom, ← Category.assoc, ← hf, Category.assoc,
      ← innerIso_hom_comp, ← Category.assoc, hp, Category.assoc, hl]
  · have hfix : c ≫ (H.innerIso s).hom = c :=
      (range_le_endomorphismFixedSubgroup_iff _ c).mp (le_of_eq hc.2)
    have hm : m ≫ (H.innerIso s).hom.hom.hom = m := by
      simp only [m, j, Grp.comp_hom_hom, Category.assoc]
      rw [← Grp.comp_hom_hom, hfix]
    rw [comp_innerIso_hom, constantPoint_base] at hm
    have hsm : s * m = m * s := mul_inv_eq_iff_eq_mul.mp hm
    change m * g * rationalPoints.map i a * (m * g)⁻¹ = s
    rw [mul_inv_rev, ← mul_assoc, mul_assoc m g, mul_assoc m, hg]
    exact (mul_inv_eq_iff_eq_mul.mpr hsm.symm)

private theorem normalizer_range {i : T.toGrp ⟶ H} {n : rationalPoints H}
    (hn : n ∈ normalizerPoints i) (t : rationalPoints T.toGrp) :
    n * rationalPoints.map i t * n⁻¹ ∈ (rationalPoints.map i).range := by
  obtain ⟨σ, hσ⟩ := hn
  refine ⟨t ≫ (CommGroupScheme.groupHom σ.hom).hom.hom, ?_⟩
  rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, ← hσ,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_base]
  rfl

private theorem conj_at_origin (α : G ≅ G) (e x z : rationalPoints G) :
    (rationalTwist α).conj x (z * e) = x⁻¹ * z * rationalPoints.map (adjointAt α e).hom x * e := by
  change x⁻¹ * (z * e) * (x ≫ α.hom.hom.hom) = _
  rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, constantPoint_base]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

private theorem conj_fixing_origin (α : G ≅ G) {e x : rationalPoints G}
    (hx : (rationalTwist α).conj x e = e) (z : rationalPoints G) :
    (rationalTwist α).conj x (z * e) = x⁻¹ * z * x * e := by
  change x⁻¹ * e * rationalPoints.mapEquiv α x = e at hx
  change x⁻¹ * (z * e) * rationalPoints.mapEquiv α x = _
  rw [mul_assoc] at hx
  simp only [mul_assoc, inv_mul_eq_iff_eq_mul.mp hx]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}

/-- The target origin acts trivially, so cancelling it leaves ordinary conjugacy. -/
private theorem target_conjugator (N : NormChart α θ) (y₁ y₂ z₁ z₂ : rationalPoints H)
    (h : (rationalTwist θ).conj y₁ (z₁ * N.e') = (rationalTwist θ).conj y₂ (z₂ * N.e')) :
    y₂ * y₁⁻¹ * z₁ * (y₂ * y₁⁻¹)⁻¹ = z₂ := by
  rw [conj_at_origin, conj_at_origin, N.central, Iso.refl_hom, rationalPoints.map_apply,
    rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, Category.comp_id] at h
  calc
    _ = y₂ * (y₁⁻¹ * z₁ * y₁) * y₂⁻¹ := by group
    _ = z₂ := by rw [mul_right_cancel h]; group

/-- In a fibre of ξ, the discrepancy is removed by twisted torus conjugation. -/
private theorem kernel_conjugator (N : NormChart α θ) (t u : rationalPoints N.P.torus.toGrp)
    (h : N.ξPoints t = N.ξPoints u) :
    ∃ s, (rationalTwist α).conj (N.sourceT s) (N.sourceT t * N.e) = N.sourceT u * N.e := by
  have hk : N.ξPoints (t * u⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨s, hs⟩ := (N.kernel _).mp hk
  let a := rationalPoints.map (CommGroupScheme.groupHom N.a.torusIso.hom)
  have ha : rationalPoints.map (adjointAt α N.e).hom (N.sourceT s) = N.sourceT (a s) := by
    change (s ≫ N.P.inclusion.hom.hom) ≫ (adjointAt α N.e).hom.hom.hom =
      (s ≫ (CommGroupScheme.groupHom N.a.torusIso.hom).hom.hom) ≫ N.P.inclusion.hom.hom
    rw [← N.pinned, Category.assoc, ← Grp.comp_hom_hom, N.a.square,
      Grp.comp_hom_hom, Category.assoc]
  have ht : s⁻¹ * t * a s = u := by
    change t * u⁻¹ = s * (a s)⁻¹ at hs
    rw [mul_inv_eq_iff_eq_mul.mp hs, ← mul_assoc, inv_mul_cancel_left,
      mul_comm (a s)⁻¹ u, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨s, ?_⟩
  rw [conj_at_origin, ha, ← map_inv, ← map_mul, ← map_mul, ht]

/-- Under Weyl compatibility a target point determines at most one geometric
twisted conjugacy class of matching source points. -/
theorem normClass : NormClassStatement.{u} := by
  intro K _ _ _ G H _ _ α θ N hW δ p₁ p₂ h₁ h₂
  obtain ⟨t₁, x₁, y₁, rfl, hy₁⟩ := h₁
  obtain ⟨t₂, x₂, y₂, rfl, hy₂⟩ := h₂
  have : Smooth H.X.hom := N.Q.isConnectedReductive.smooth
  obtain ⟨n, hn, hnorm⟩ := normalizer_conjugator N.Q.isMaximalTorus
    (N.ξPoints t₁) (N.ξPoints t₂) (y₂ * y₁⁻¹)
    (target_conjugator N y₁ y₂ _ _ (hy₁.trans hy₂.symm))
  -- The chart uses right conjugation, while the normalizer above acts on the left.
  obtain ⟨x, hx, hlift⟩ := hW n⁻¹
    (fun t => by rw [inv_inv]; exact normalizer_range hn t)
    (normalizer_range ((normalizerPoints _).inv_mem hn))
  obtain ⟨t, hxt, ht⟩ := hlift t₁
  rw [inv_inv] at ht
  have : Mono N.Q.inclusion.hom.hom := N.Q.isMaximalTorus.2.1.mono_overHom
  have heq : N.ξPoints t = N.ξPoints t₂ :=
    (cancel_mono N.Q.inclusion.hom.hom).mp (ht.symm.trans hnorm)
  obtain ⟨s, hs⟩ := kernel_conjugator N t t₂ heq
  refine ⟨x₁⁻¹ * (x * (N.sourceT s * x₂)), ?_⟩
  rw [← TwistedSpace.conj_mul, mul_inv_cancel_left, TwistedSpace.conj_mul,
    conj_fixing_origin α hx, hxt, TwistedSpace.conj_mul, hs]

end Langlands.Endoscopy.SimultaneousTransfer
