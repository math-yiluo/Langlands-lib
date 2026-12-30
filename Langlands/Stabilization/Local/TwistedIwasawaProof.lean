import Langlands.Stabilization.Local.TwistedIwasawa
import Langlands.Stabilization.Local.WeightedReal.OrbitalCancellationProof
import Langlands.Endoscopy.SimultaneousTransfer.RowCoverage
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralKernelStep
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Mathlib.Data.Finset.NoncommProd

/-! # Descent of an inner power and the twisted integration map -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.TwistedIwasawa

open GroupScheme Endoscopy.SimultaneousTransfer
open GroupScheme.GaloisPointComparison GroupScheme.GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

private theorem orbit_product {H Γ : Type} [Group H] [Group Γ]
    (r : Γ → MulAut H) (h1 : ∀ x, r 1 x = x) (hm : ∀ s t x, r (s * t) x = r s (r t x))
    (α : MulAut H) (hr : ∀ s x, r s (α x) = α (r s x))
    (t : H) (ht : MulAut.conj t = α) (hf : (Set.range fun s => r s t).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : H, (∀ s, r s z = z) ∧ MulAut.conj z = α ^ n := by
  let B := hf.toFinset
  have mem (x : H) : x ∈ B ↔ ∃ s, r s t = x := hf.mem_toFinset
  have hc (x : H) (hx : x ∈ B) : MulAut.conj x = α := by
    obtain ⟨s, rfl⟩ := (mem _).mp hx
    ext y
    obtain ⟨w, rfl⟩ := (r s).surjective y
    rw [← hr, ← ht, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
  have comm : {x | x ∈ B.val}.Pairwise Commute := by
    intro x hx y hy _
    have h : MulAut.conj x y = MulAut.conj y y := by
      rw [hc x hx, hc y hy]
    rw [MulAut.conj_apply, MulAut.conj_apply, mul_inv_cancel_right] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  refine ⟨B.card, Finset.card_pos.mpr ⟨t, (mem t).mpr ⟨1, h1 t⟩⟩,
    B.val.noncommProd comm, ?_, ?_⟩
  · intro s
    have he : B.map (r s).toEquiv.toEmbedding = B := by
      ext x
      rw [Finset.mem_map, mem]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨d, rfl⟩ := (mem _).mp hy
        exact ⟨s * d, hm s d t⟩
      · rintro ⟨d, rfl⟩
        refine ⟨r (s⁻¹ * d) t, (mem _).mpr ⟨_, rfl⟩, ?_⟩
        change r s (r (s⁻¹ * d) t) = r d t
        rw [← hm, mul_inv_cancel_left]
    have hv : B.val.map (r s) = B.val := congrArg Finset.val he
    rw [Multiset.map_noncommProd]
    congr 1
  · rw [Multiset.map_noncommProd]
    apply (Multiset.noncommProd_eq_pow_card _ _ α ?_).trans
    · rw [Multiset.card_map]
      rfl
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hc x hx

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private theorem finite_orbit (t : rationalPoints (baseChanged F (AlgebraicClosure F) G)) :
    (Set.range fun s => rationalConjugate F (AlgebraicClosure F) G s t).Finite := by
  let K := AlgebraicClosure F
  let b := baseChangeCoeffEquiv F K G
  let d := coordinates F G K
  let x := d (b t)
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType F (AffineCoordinateRing F G.X)).out
  let S := x '' (s : Set (AffineCoordinateRing F G.X))
  let D := IntermediateField.adjoin F S
  have : S.Finite := s.finite_toSet.image x
  have : FiniteDimensional F D := IntermediateField.finiteDimensional_adjoin
    (fun y _ => Algebra.IsIntegral.isIntegral y)
  let c (σ : K ≃ₐ[F] K) : D →ₐ[F] K := σ.toAlgHom.comp D.val
  let a (σ : K ≃ₐ[F] K) := rationalConjugate F K G σ t
  have he (σ τ : K ≃ₐ[F] K) (h : c σ = c τ) : a σ = a τ := by
    apply b.injective
    apply d.injective
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro y hy
    have hy' : x y ∈ D := IntermediateField.subset_adjoin F S ⟨y, hy, rfl⟩
    simp only [d, b, a, baseChangeCoeffEquiv_rationalConjugate, coordinates_conjugate]
    exact DFunLike.congr_fun h (⟨x y, hy'⟩ : D)
  let f : Set.range c → rationalPoints (baseChanged F K G) := fun u => a u.property.choose
  apply (Set.finite_range f).subset
  rintro _ ⟨σ, rfl⟩
  exact ⟨⟨c σ, σ, rfl⟩, he _ _ (show c _ = c σ from
    (show ∃ τ, c τ = c σ from ⟨σ, rfl⟩).choose_spec)⟩

omit [LocallyOfFiniteType G.X.hom] in
private theorem descend_point [CharZero F] (z : rationalPoints (baseChanged F (AlgebraicClosure F) G))
    (hz : ∀ s, rationalConjugate F (AlgebraicClosure F) G s z = z) :
    ∃ x, rationalExtend F (AlgebraicClosure F) G x = z := by
  let K := AlgebraicClosure F
  let b := baseChangeCoeffEquiv F K G
  have h : b z ∈ fixedSubgroup F K G := by
    intro s
    exact (baseChangeCoeffEquiv_rationalConjugate F K G s z).symm.trans (congrArg b (hz s))
  obtain ⟨x, hx⟩ := (mem_range_extend_iff_algebraic F K G (b z)).mpr h
  refine ⟨(rationalCoeffEquiv F G).symm x, b.injective ?_⟩
  change baseChangeCoeffEquiv F K G (rationalExtend F K G ((rationalCoeffEquiv F G).symm x)) =
    b z
  rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply]
  exact hx

private theorem inner_power [CharZero F] (θ : G ≅ G) (hi : GeometricallyInner θ) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : rationalPoints G, ∀ g,
      (rationalPoints.mapEquiv θ : rationalPoints G → rationalPoints G)^[n] g = z * g * z⁻¹ := by
  let K := AlgebraicClosure F
  let b := GroupScheme.baseChange (baseMap F K)
  let α : MulAut (rationalPoints (baseChanged F K G)) := rationalPoints.mapEquiv (b.mapIso θ)
  obtain ⟨t, ht⟩ := hi
  have ht' : MulAut.conj t = α := by
    change b.mapIso θ = (baseChanged F K G).innerIso t at ht
    ext y
    unfold α
    rw [ht, rationalPoints.mapEquiv_apply, rationalPoints_map_innerIso]
    rfl
  obtain ⟨n, hn, w, hw, he⟩ := orbit_product (rationalConjugate F K G)
    (rationalConjugate_one F K G) (rationalConjugate_mul F K G) α
    (fun s x => rationalConjugate_naturality F K θ.hom s x) t ht' (finite_orbit t)
  obtain ⟨z, hz⟩ := descend_point w hw
  refine ⟨n, hn, z, ?_⟩
  intro g
  let j := rationalExtend F K G
  have hj : Function.Injective j :=
    (baseChangeCoeffEquiv F K G).symm.injective.comp
      ((extend_injective F K G).comp (rationalCoeffEquiv F G).injective)
  have heq (k : ℕ) :
      j ((rationalPoints.mapEquiv θ : rationalPoints G → rationalPoints G)^[k] g) =
      (α ^ k) (j g) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← ih]
      exact rationalExtend_map F K θ.hom _
  apply hj
  change j z = w at hz
  rw [heq, ← he, MulAut.conj_apply, map_mul, map_mul, map_inv, hz]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem iterate_iso (θ : G ≅ G) (n : ℕ) (g : rationalPoints G) :
    rationalPoints.mapEquiv ((fun e : G ≅ G => e ≪≫ θ)^[n] (Iso.refl _)) g =
      (rationalPoints.mapEquiv θ : rationalPoints G → rationalPoints G)^[n] g := by
  induction n with
  | zero => simp [rationalPoints.map_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, Iso.trans_hom,
      Grp.comp_hom_hom, Category.assoc]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

private theorem rational_power (X : SourceSpace F) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : rationalPoints X.G, ∀ g,
      (rationalPoints.mapEquiv X.α : rationalPoints X.G → rationalPoints X.G)^[n] g =
        z * g * z⁻¹ := by
  obtain ⟨n, hn, hi⟩ := X.D.finiteOrder.inner_power
  obtain ⟨k, hk, z, hz⟩ := inner_power _ hi
  refine ⟨n * k, Nat.mul_pos hn hk, z, ?_⟩
  intro g
  rw [Function.iterate_mul, ← hz, funext (iterate_iso X.α n)]

private theorem invariant (X : SourceSpace F) :
    MeasurePreserving (rationalPoints.mapEquiv X.α) X.D.dg X.D.dg := by
  let e : rationalPoints X.G ≃ₜ* rationalPoints X.G :=
    { toMulEquiv := rationalPoints.mapEquiv X.α
      continuous_toFun := continuous_rationalPointMap F X.α.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F X.α.inv.hom.hom }
  have : X.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.rationalHaar_isMulRightInvariant X.D.reductive X.D.dg
  obtain ⟨n, hn, z, hz⟩ := rational_power X
  exact WeightedReal.measurePreserving_of_iterate_inner X.D.dg e n hn.ne' z⁻¹
    (fun g => by rw [inv_inv]; exact hz g)

/-- Precompose the twisted chart with the Levi automorphism to recover
the ordinary Iwasawa map followed by a twist and a left translation. -/
theorem twistedIwasawa : Statement := by
  intro F _ _ _ _ _ X
  refine ⟨rational_power X, invariant X, ?_⟩
  intro M L x
  let C := L.L.chart
  have : SecondCountableTopology C.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology C.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace C.U := C.closed.locallyCompactSpace
  have : CompactSpace C.K := isCompact_iff_compactSpace.mp C.compact
  let vol := M.D.dg.prod (C.du.prod C.dk)
  let β := rationalPoints.mapEquiv M.α
  let α := rationalPoints.mapEquiv X.α
  let w := fun q : rationalPoints M.G × (C.U × C.K) => C.i q.1 * C.uk q.2
  let t := fun q : rationalPoints M.G × (C.U × C.K) =>
    x⁻¹ * (rationalTwist X.α).right (C.j q.1) (C.uk q.2)
  have huk : Continuous C.uk := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have hw : MeasurePreserving w vol X.D.dg :=
    ⟨((C.i.continuous.comp continuous_fst).mul (huk.comp continuous_snd)).measurable,
      L.measures.iwasawa.symm⟩
  have hb : MeasurePreserving (Prod.map β id) vol vol :=
    (invariant M).prod (MeasurePreserving.id _)
  have ht : Measurable t := by
    change Measurable (fun q : rationalPoints M.G × (C.U × C.K) =>
      x⁻¹ * (C.j q.1 * α (C.uk q.2)))
    exact measurable_const.mul ((C.continuous_j.measurable.comp measurable_fst).mul
      ((invariant X).measurable.comp (huk.measurable.comp measurable_snd)))
  have hj (m : rationalPoints M.G) : C.j (β m) = C.j 1 * α (C.i m) := by
    have h : C.j (1 * β m) = C.j 1 * α (C.i m) := C.right 1 m
    rwa [one_mul] at h
  have he : t ∘ Prod.map β id = (fun g => (x⁻¹ * C.j 1) * g) ∘ α ∘ w := by
    funext q
    change x⁻¹ * (C.j (β q.1) * α (C.uk q.2)) = x⁻¹ * C.j 1 * α (C.i q.1 * C.uk q.2)
    rw [hj, map_mul, mul_assoc, mul_assoc]
  refine ⟨ht, ?_⟩
  change vol.map t = X.D.dg
  rw [← hb.map_eq, Measure.map_map ht hb.measurable, he]
  exact ((measurePreserving_mul_left X.D.dg _).comp ((invariant X).comp hw)).map_eq

end Langlands.Stabilization.Local.TwistedIwasawa
