import Langlands.GroupScheme.Reductive.PinnedAutomorphismGroupProof
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Reductive.AdjointRootSpan
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Langlands.GroupScheme.Reductive.GeometricAdjoint
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Automorphisms of adjoint groups have finite outer order -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace RootPairing.Equiv

variable {κ R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- If the roots span the weight space, an automorphism of a root pairing is determined by
its permutation of the roots. -/
theorem indexHom_injective_of_rootSpan_eq_top (P : RootPairing κ R M N)
    (h : P.rootSpan R = ⊤) : Function.Injective (indexHom P) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply weightHom_injective P
  rw [map_one]
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on_range (v := P.root) ?_ ?_
  · exact h
  · intro i
    have hi : g.indexEquiv i = i := by
      change indexHom P g i = i
      rw [hg]
      rfl
    change g • P.root i = P.root i
    rw [← root_indexEquiv_eq_smul, hi]

/-- With finitely many roots spanning the weight space, a root pairing has finitely many
automorphisms. -/
theorem finite_aut_of_rootSpan_eq_top [Finite κ] (P : RootPairing κ R M N)
    (h : P.rootSpan R = ⊤) : Finite (RootPairing.Aut P) :=
  Finite.of_injective _ (indexHom_injective_of_rootSpan_eq_top P h)

end RootPairing.Equiv

namespace Langlands.GroupScheme

/-- A rational point of the adjoint quotient of a group over an algebraically closed field
lifts to a rational point of the group. -/
theorem IsAdjointQuotient.exists_basePoint_lift {k : Type u} [Field k] [IsAlgClosed k]
    {G A : GroupScheme (Spec (CommRingCat.of k))} {q : G ⟶ A} (hq : IsAdjointQuotient q)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X) :
    ∃ n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X, n ≫ q.hom.hom = x := by
  have : Surjective q.hom.hom.left := hq.surjective
  have : LocallyOfFinitePresentation q.hom.hom.left := hq.locallyOfFinitePresentation
  obtain ⟨z, hz⟩ := exists_rationalPoint_lift_of_mem_range q.hom.hom.left x.left
    (q.hom.hom.left.surjective _)
  have hzw : z ≫ G.X.hom = 𝟙 (Spec (CommRingCat.of k)) := by
    have h1 := Over.w q.hom.hom
    have h2 := Over.w x
    simp only [Over.mk_hom] at h2
    rw [← h1, ← Category.assoc, hz, h2]
  refine ⟨Over.homMk z (by simpa using hzw), ?_⟩
  ext1
  exact hz

/-- **Finite outer order for adjoint groups.** Every automorphism `α` of an adjoint group
over an algebraically closed field has a positive power that is inner: `α ^ m = Int(n)`
for a rational point `n`. -/
theorem IsAdjoint.exists_pow_eq_innerIso {k : Type u} [Field k] [IsAlgClosed k]
    {A : GroupScheme (Spec (CommRingCat.of k))} (hA : IsAdjoint A) (α : A ≅ A) :
    ∃ m : ℕ, 0 < m ∧ ∃ n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X,
      (Aut.of α) ^ m = Aut.of (A.innerIso n) := by
  have hGr := hA.isSemisimple.isConnectedReductive
  have := hGr.isAffineHom
  have := hGr.smooth
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed A
  obtain ⟨p⟩ := splitPinningExistence k A hGr T hT i hi
  obtain ⟨A', q, hq⟩ := adjointQuotientExistence k A hGr
  obtain ⟨inn, π, hinn, -, hker, -⟩ := pinnedAutomorphismGroup k A A' p q hq
  have hspan : p.rootDatum.rootSpan ℤ = ⊤ :=
    hA.rootSpan_eq_top p.isSplitTorus p.isMaximalTorus p.rootDatum p.isRootDatum p.isReduced
  have : Finite (RootPairing.Aut p.rootDatum) :=
    RootPairing.Equiv.finite_aut_of_rootSpan_eq_top p.rootDatum hspan
  let a : CategoryTheory.Aut A := Aut.of α
  refine ⟨orderOf (π a), orderOf_pos (π a), ?_⟩
  have hmem : a ^ orderOf (π a) ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  rw [hker] at hmem
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨n, rfl⟩ := hq.exists_basePoint_lift x
  refine ⟨n, ?_⟩
  rw [← hx, hinn, SplitPinning.innerAction_basePointIso_lift hq n]

/-! ### Powers of an automorphism in iterate form -/

/-- The `m`-th power in `Aut X` is the `m`-fold composite of the automorphism. -/
theorem aut_pow_asIso {C : Type*} [Category C] {X : C} (α : X ≅ X) (m : ℕ) :
    ((Aut.of α) ^ m).asIso = (fun e : X ≅ X => e ≪≫ α)^[m] (Iso.refl X) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Aut.mul_asIso, ih, Function.iterate_succ_apply']

/-- A functor carries the `m`-fold composite of an automorphism to the `m`-fold composite
of its image. -/
theorem mapIso_iterate_trans {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {X : C}
    (α : X ≅ X) (m : ℕ) :
    Φ.mapIso ((fun e : X ≅ X => e ≪≫ α)^[m] (Iso.refl X)) =
      (fun e : Φ.obj X ≅ Φ.obj X => e ≪≫ Φ.mapIso α)^[m] (Iso.refl _) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Functor.mapIso_trans, ih]

/-! ### Rational points, inner automorphisms and Galois conjugation -/

/-- On rational points, the inner automorphism of a rational point `g` is conjugation
by `g`. -/
theorem rationalPoints_map_innerIso_hom {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (g z : rationalPoints G) :
    rationalPoints.map (G.innerIso g).hom z = g * z * g⁻¹ := by
  rw [rationalPoints.map_apply, comp_innerIso_hom,
    ← PinnedAutomorphismGroup.comp_eq_constantPoint (𝟙 _) g, Category.id_comp]

/-- Base change along a flat surjective morphism is faithful on homomorphisms. -/
private theorem baseChange_map_injective_of_flat {S S' : Scheme.{u}} (b : S' ⟶ S) [Flat b]
    [Surjective b] {H G : GroupScheme S} {u v : H ⟶ G}
    (h : (GroupScheme.baseChange b).map u = (GroupScheme.baseChange b).map v) : u = v := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  have : Flat (Limits.pullback.fst H.X.hom b) := inferInstance
  have : Surjective (Limits.pullback.fst H.X.hom b) := inferInstance
  have : Epi (Limits.pullback.fst H.X.hom b) := Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (Limits.pullback.fst H.X.hom b)).mp
  have h1 := congrArg (fun w => w.hom.hom.left ≫ Limits.pullback.fst G.X.hom b) h
  have hu : ((GroupScheme.baseChange b).map u).hom.hom.left ≫ Limits.pullback.fst G.X.hom b =
      Limits.pullback.fst H.X.hom b ≫ u.hom.hom.left := Limits.pullback.lift_fst _ _ _
  have hv : ((GroupScheme.baseChange b).map v).hom.hom.left ≫ Limits.pullback.fst G.X.hom b =
      Limits.pullback.fst H.X.hom b ≫ v.hom.hom.left := Limits.pullback.lift_fst _ _ _
  simp only at h1
  exact hu.symm.trans (h1.trans hv)

open GaloisPointComparison in
/-- Coefficient conjugation commutes with base-changed homomorphisms on rational points. -/
private theorem rationalConjugate_map_baseChange' {k K : Type u} [Field k] [Field K]
    [Algebra k K] {G H : GroupScheme (Spec (CommRingCat.of k))}
    (f : G ⟶ H) (σ : K ≃ₐ[k] K) (s : rationalPoints (baseChanged k K G)) :
    rationalConjugate k K H σ
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap k K)).map f) s) =
      rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap k K)).map f)
        (rationalConjugate k K G σ s) := by
  apply (baseChangeCoeffEquiv k K H).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_rationalConjugate]
  exact DFunLike.congr_fun
    (G.affinePointsTarget_naturality f (CommAlgCat.ofHom σ.toAlgHom))
    (baseChangeCoeffEquiv k K G s)

open GaloisPointComparison in
/-- **Galois descent of rational points.** A rational point over an extension `E / K` that
is fixed by every `K`-automorphism of `E` comes from a rational point over `K`, provided
the elements of `E` fixed by all these automorphisms lie in `K`. -/
theorem exists_rationalExtend_of_forall_fixed {K E : Type u} [Field K] [Field E] [Algebra K E]
    (hfix : ∀ z : E, (∀ τ : E ≃ₐ[K] E, τ z = z) → z ∈ Set.range (algebraMap K E))
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    (a : rationalPoints (baseChanged K E G))
    (ha : ∀ τ : E ≃ₐ[K] E, rationalConjugate K E G τ a = a) :
    ∃ b, rationalExtend K E G b = a := by
  let x := baseChangeCoeffEquiv K E G a
  have hx (τ : E ≃ₐ[K] E) : GaloisPoint.conjugate K E G τ x = x := by
    unfold x
    rw [← baseChangeCoeffEquiv_rationalConjugate, ha]
  let f := GaloisPoint.coordinates K G E x
  let i := Algebra.ofId K E
  have hf (r) : f r ∈ i.range := by
    apply hfix
    intro τ
    unfold f
    rw [← GaloisPoint.coordinates_conjugate, hx]
  let e := AlgEquiv.ofInjective i (algebraMap K E).injective
  let b := e.symm.toAlgHom.comp (f.codRestrict i.range hf)
  refine ⟨(rationalCoeffEquiv K G).symm ((GaloisPoint.coordinates K G K).symm b), ?_⟩
  apply (baseChangeCoeffEquiv K E G).injective
  rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply]
  apply (GaloisPoint.coordinates K G E).injective
  ext r
  rw [GaloisPoint.coordinates_extend, Equiv.apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict i.range hf r))

/-- Over a separably closed field, a rational point of an adjoint group that commutes with
every rational point is trivial. -/
theorem IsAdjoint.eq_one_of_forall_commute {k : Type u} [Field k] [IsSepClosed k]
    {A : GroupScheme (Spec (CommRingCat.of k))} (hA : IsAdjoint A) (w : rationalPoints A)
    (hw : ∀ z : rationalPoints A, w * z = z * w) : w = 1 := by
  have hGr := hA.isSemisimple.isConnectedReductive
  have := hGr.isAffineHom
  have := hGr.smooth
  have : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ A.X.hom
  have hinn : (A.innerIso w).hom.hom.hom = 𝟙 A.X := by
    apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
      (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
        k A.X)
    intro p
    rw [Category.comp_id]
    change rationalPoints.map (A.innerIso w).hom p = p
    rw [rationalPoints_map_innerIso_hom, hw, mul_assoc, mul_inv_cancel, mul_one]
  have hmem : w ∈ (center A).carrier (Over.mk (𝟙 _)) := by
    intro W q z
    change (q ≫ w) * z = z * (q ≫ w)
    have h := comp_innerIso_hom A w W z
    rw [hinn, Category.comp_id] at h
    rw [PinnedAutomorphismGroup.comp_eq_constantPoint q w]
    calc A.constantPoint w W * z
        = (A.constantPoint w W * z * (A.constantPoint w W)⁻¹) * A.constantPoint w W := by
          group
      _ = z * A.constantPoint w W := by rw [← h]
  rw [hA.center_eq_bot] at hmem
  exact hmem

/-- **Finite outer order for adjoint groups in characteristic zero**, in the iterate form:
every automorphism `α` of a connected reductive adjoint group over a field of
characteristic zero has a positive power `α ^ m` equal to the inner automorphism of a
rational point. -/
def AdjointOuterFiniteOrderStatement : Prop := ∀ (F : Type) [Field F] [CharZero F]
  (A : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive A → IsAdjoint A →
  ∀ α : A ≅ A, ∃ m : ℕ, 0 < m ∧ ∃ x : rationalPoints A,
    (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) = A.innerIso x

open GaloisPointComparison in
/-- Over a field in any universe an adjoint automorphism has an inner positive iterate. -/
theorem IsAdjoint.exists_iterate_eq_innerIso {F : Type u} [Field F] [CharZero F]
    {A : GroupScheme (Spec (CommRingCat.of F))} (hA : IsAdjoint A) (hGr : IsConnectedReductive A)
    (α : A ≅ A) : ∃ m : ℕ, 0 < m ∧ ∃ x : rationalPoints A,
      (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) = A.innerIso x := by
  let K := AlgebraicClosure F
  let b := baseMap F K
  have hAK : IsAdjoint (baseChanged F K A) := hA.baseChange_fieldExtension
  obtain ⟨m, hm, y, hy⟩ := hAK.exists_pow_eq_innerIso ((GroupScheme.baseChange b).mapIso α)
  let φ : A ≅ A := (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _)
  have hφ : (GroupScheme.baseChange b).mapIso φ = (baseChanged F K A).innerIso y := by
    have h := congrArg Aut.asIso hy
    rw [aut_pow_asIso] at h
    rw [mapIso_iterate_trans]
    exact h
  have hpt (z : rationalPoints (baseChanged F K A)) :
      rationalPoints.map ((GroupScheme.baseChange b).map φ.hom) z = y * z * y⁻¹ := by
    rw [← Functor.mapIso_hom, hφ, rationalPoints_map_innerIso_hom]
  have hfix (σ : K ≃ₐ[F] K) : rationalConjugate F K A σ y = y := by
    set ρ := rationalConjugate F K A σ
    have hρ (z : rationalPoints (baseChanged F K A)) :
        ρ y * ρ z * (ρ y)⁻¹ = y * ρ z * y⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, ← hpt, rationalConjugate_map_baseChange', hpt]
    have hw : ∀ z, (y⁻¹ * ρ y) * z = z * (y⁻¹ * ρ y) := by
      intro z
      obtain ⟨z', rfl⟩ := ρ.surjective z
      calc y⁻¹ * ρ y * ρ z' = y⁻¹ * (ρ y * ρ z' * (ρ y)⁻¹) * ρ y := by group
        _ = y⁻¹ * (y * ρ z' * y⁻¹) * ρ y := by rw [hρ z']
        _ = ρ z' * (y⁻¹ * ρ y) := by group
    have h1 := hAK.eq_one_of_forall_commute _ hw
    rw [inv_mul_eq_one] at h1
    exact h1.symm
  have := hGr.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨x, hx⟩ := exists_rationalExtend_of_forall_fixed
    (fun z hz => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr hz) A y hfix
  refine ⟨m, hm, x, ?_⟩
  apply Iso.ext
  obtain ⟨hs, hfl, -⟩ := fieldExtension_fpqc F K
  let : Surjective b := hs
  let : Flat b := hfl
  apply baseChange_map_injective_of_flat b
  change (GroupScheme.baseChange b).map φ.hom = _
  rw [← Functor.mapIso_hom, hφ, baseChange_innerIso_hom,
    ← rationalExtend_eq_baseChangeBasePoint, hx]

/-- Finite outer order in the statement's universe. -/
theorem adjointOuterFiniteOrder : AdjointOuterFiniteOrderStatement :=
  fun _ _ _ _ hGr hA => hA.exists_iterate_eq_innerIso hGr

end Langlands.GroupScheme
