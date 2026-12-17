import Langlands.Ngo.CameralComparison
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.Ngo.ChevalleyDominance
import Langlands.GroupScheme.Lie.AdjointElementStabilizerProof
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme Opposite
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj TensorProduct
universe u

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
  {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}
  {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "C" => toralInvariants k p.rootDatum
local notation "J" => regularCentralizer b ε
local notation "φ" => regularCentralizerInclusion b ε
local notation "iT" => p.inclusion.hom.hom
local notation "R" => CommRingCat.of k

private theorem generic_conjugator (hg : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : S →ₐ[k] K) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) :
    ∃ (ξ : lieKernel p.torus.toGrp K) (g : Lie.AffinePoints G K), IsToralTangent ξ x ∧
      Lie.vectorPoints G K (G.adjoint K g (toralVector p ξ)) =
        (algSpec R).map (CommAlgCat.ofHom (x.comp (C).val)).op ≫ ε := by
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ξ, hξ⟩ := (e K).surjective x
  have ht : IsToralTangent ξ x := hξ ▸ he K ξ
  let c := x.comp (C).val
  let y := toralBasePoints k p.rootDatum K c ≫ ε
  have htor : Lie.vectorPoints G K (toralVector p ξ) ≫ χ = toralBasePoints k p.rootDatum K c := by
    rw [toralVector, hχ.toral_eq ht]
    exact ((algSpec R).map_comp (CommAlgCat.ofHom x).op (CommAlgCat.ofHom (C).val).op).symm
  have hy : Lie.vectorPoints G K ((Lie.vectorPoints G K).symm y) ≫ χ =
      toralBasePoints k p.rootDatum K c := by
    rw [Equiv.apply_symm_apply, show y = toralBasePoints k p.rootDatum K c ≫ ε from rfl, Category.assoc, hε.1, Category.comp_id]
  obtain ⟨g, hg'⟩ := lieRegularSemisimpleProof.conjugate hg hχ (c := c) hu htor hy
  exact ⟨ξ, g, ht, (congrArg (Lie.vectorPoints G K) hg').trans (Equiv.apply_symm_apply _ y)⟩

private theorem center_of_conjugator (hj : IsComparison p b ε j)
    (x : S →ₐ[k] A) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (ξ : lieKernel p.torus.toGrp A) (hξ : IsToralTangent ξ x) (g : Lie.AffinePoints G A)
    (hg : Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
        (algSpec R).map (CommAlgCat.ofHom (x.comp (C).val)).op ≫ ε)
    (a : affinePoints J (testAt p.rootDatum x)) (t : Lie.AffinePoints p.torus.toGrp A)
    (ht : t ≫ iT ∈ (center G).carrier _)
    (ha : (a ≫ (φ).hom.hom).left ≫ pullback.fst G.X.hom (toralBase k p.rootDatum).hom =
      (t ≫ iT).left) (lam : characterLattice p.torus) :
    evaluation p.rootDatum x ((j.app (testAt p.rootDatum x) a).val (.ofAdd lam)) =
      (SplitCharacterPoint.value lam t : A) := by
  obtain ⟨t', ha', hval⟩ := hj A x hu ξ hξ g hg a
  have h : t ≫ iT = g * (t' ≫ iT) * g⁻¹ := Over.OverMorphism.ext (ha.symm.trans ha')
  have hm : Mono iT := p.isMaximalTorus.2.1.mono_overHom
  have he : t = t' := by
    apply (cancel_mono iT).mp
    apply mul_left_cancel (a := g)
    rw [← (commute_of_mem_center ht g).eq, h, inv_mul_cancel_right]
  subst t'
  exact congrArg Units.val (hval lam)

private theorem lift_center (hb : Lie.RepresentsAdjoint G b)
    [Algebra C A] [IsScalarTower k C A] (z : Lie.AffinePoints G A)
    (hz : z ∈ (center G).carrier _) :
    ∃ a : affinePoints J (CommAlgCat.of C A),
      (a ≫ (φ).hom.hom).left ≫ pullback.fst G.X.hom (toralBase k p.rootDatum).hom = z.left := by
  let q := (Lie.affineBaseChangeEquiv k C G A).symm z
  have hq : Lie.affineBaseChangeEquiv k C G A q = z := MulEquiv.apply_symm_apply _ z
  have hc : baseChangePointsEquiv (toralBase k p.rootDatum).hom G _ q ∈
      (center G).carrier _ := by
    rw [← hq] at hz
    have h := (center G).comp_mem (Lie.affineBaseTestIso k C A).hom hz
    change (Lie.affineBaseTestIso k C A).hom ≫ (Lie.affineBaseTestIso k C A).inv ≫ _ ∈ _ at h
    rw [Iso.hom_inv_id_assoc] at h
    exact h
  have hmem := (mem_range_fibreInclusion_iff b ε _ q).mpr
    (b.act_eq_of_mem_kernel (Lie.center_le_adjoint_kernel G b hb _ hc) _)
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hmem
  refine ⟨a, ?_⟩
  rw [ha]
  exact (Lie.affineBaseChangeEquiv_left k C G A q).symm.trans
    (congrArg CommaMorphism.left hq)

local notation "πG" => pullback.fst G.X.hom (algebraBaseMap k C)

/-- Evaluation along a toral lift commutes with a change of test. -/
theorem comparison_evaluation (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    {D : Test k p.rootDatum} (a : affinePoints J D) (x : S →ₐ[k] B)
    (f : D ⟶ testAt p.rootDatum x) (e : coverRing k p.rootDatum D →+* B)
    (he : ∀ (s : S) (d : D), e (s ⊗ₜ[C] d) = x s * f.hom d)
    (lam : characterLattice p.torus) :
    e ((j.app D a).val (.ofAdd lam)) = evaluation p.rootDatum x
      ((j.app _ (affinePointMap J f a)).val (.ofAdd lam)) := by
  have hv : ∀ y, e y = evaluation p.rootDatum x (coverMap f y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, ha, hb]
    | tmul s d =>
      rw [he]
      exact (evaluation_tmul p.rootDatum x s (f.hom d)).symm
  rw [hv]
  have hn : (fixed k p.rootDatum).map f (j.app D a) = j.app _ (affinePointMap J f a) :=
    (ConcreteCategory.congr_hom (j.naturality f) a).symm
  rw [← hn]
  rfl

private theorem mapped_projection [Algebra C A] (a : affinePoints J (CommAlgCat.of C A))
    (x : S →ₐ[k] B) (f : CommAlgCat.of C A ⟶ testAt p.rootDatum x)
    {t : Lie.AffinePoints p.torus.toGrp A} (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left)
    (l : A →ₐ[k] B) (h : ∀ a, f.hom a = l a) :
    (affinePointMap J f a ≫ (φ).hom.hom).left ≫ πG =
      (Lie.affineMap p.torus.toGrp l t ≫ iT).left := by
  rw [affinePointMap_apply, Category.assoc, Over.comp_left, Category.assoc, ha,
    Lie.affineMap_apply, Category.assoc, Over.comp_left]
  let := (x.comp (C).val).toRingHom.toAlgebra
  have hf : (CommRingCat.ofHom (show A →+* B from f.hom.toRingHom)) = CommRingCat.ofHom l.toRingHom := by
    apply CommRingCat.hom_ext
    exact RingHom.ext h
  exact congrArg (fun u => Spec.map u ≫ (t ≫ iT).left) hf

private theorem generic_point :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (x : S →ₐ[k] K), Function.Injective x := by
  let e := SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis k (k ⊗[ℤ] characterLattice p.torus))
  let : IsDomain S := e.injective.isDomain e
  let K := AlgebraicClosure (FractionRing S)
  let x := (IsScalarTower.toAlgHom k (FractionRing S) K).comp (IsScalarTower.toAlgHom k S (FractionRing S))
  exact ⟨K, inferInstance, inferInstance, inferInstance, x,
    (algebraMap (FractionRing S) K).injective.comp (IsFractionRing.injective S (FractionRing S))⟩

private theorem center_at_generic (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : S →ₐ[k] K) (hx : Function.Injective x) (l : K →ₐ[k] A)
    (a : affinePoints J (testAt p.rootDatum (l.comp x))) (t : Lie.AffinePoints p.torus.toGrp A)
    (ht : t ≫ iT ∈ (center G).carrier _) (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left)
    (lam : characterLattice p.torus) :
    evaluation p.rootDatum (l.comp x) ((j.app _ a).val (.ofAdd lam)) =
      (SplitCharacterPoint.value lam t : A) := by
  have hu : IsUnit (x (rootDiscriminant k p.rootDatum).val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff x hx).mpr (Chevalley.discriminant_ne_zero p hg))
  obtain ⟨ξ, g, hξ, h⟩ := generic_conjugator hg hχ hε x hu
  refine center_of_conjugator hj (l.comp x) (hu.map l) _ (Chevalley.tangent_map p hξ l)
    (Lie.affineMap G l g) ?_ a t ht ha lam
  rw [← Chevalley.vector_map, ← adjoint_naturality]
  refine (Lie.vectorPoints_naturality G l _).trans ?_
  rw [h, ← Category.assoc, ← Functor.map_comp]
  rfl

private theorem center_image {t : Lie.AffinePoints p.torus.toGrp A}
    (ht : t ≫ iT ∈ (center G).carrier _) (f : A →ₐ[k] B) :
    Lie.affineMap p.torus.toGrp f t ≫ iT ∈ (center G).carrier _ := by
  rw [Lie.affineMap_apply, Category.assoc]
  exact (center G).comp_mem _ ht

private theorem center_diagonal_map (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    (x : S →ₐ[k] A) (a : affinePoints J (testAt p.rootDatum x)) (t : Lie.AffinePoints p.torus.toGrp A)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) (l : A →ₐ[k] B) (y : S →ₐ[k] B)
    (hy : ∀ s, l (x s) = y s) (lam : characterLattice p.torus) :
    ∃ a' : affinePoints J (testAt p.rootDatum y),
      (a' ≫ (φ).hom.hom).left ≫ πG = (Lie.affineMap p.torus.toGrp l t ≫ iT).left ∧
      l (evaluation p.rootDatum x ((j.app _ a).val (.ofAdd lam))) =
        evaluation p.rootDatum y ((j.app _ a').val (.ofAdd lam)) := by
  let := (x.comp (C).val).toRingHom.toAlgebra
  let := (y.comp (C).val).toRingHom.toAlgebra
  let f' : A →ₐ[C] B := { l.toRingHom with commutes' := fun c => hy c.val }
  let f : testAt p.rootDatum x ⟶ testAt p.rootDatum y := CommAlgCat.ofHom f'
  refine ⟨affinePointMap J f a, mapped_projection (A := A) a y f ha l (fun _ => rfl), ?_⟩
  refine comparison_evaluation j a y f (l.toRingHom.comp (evaluation p.rootDatum x)) ?_ lam
  intro s d
  change l (evaluation p.rootDatum x (s ⊗ₜ[C] (d : A))) = y s * l d
  rw [evaluation_tmul, map_mul, hy]

private theorem center_of_injective (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (y : S →ₐ[k] A) (a : affinePoints J (testAt p.rootDatum y))
    (t : Lie.AffinePoints p.torus.toGrp A) (ht : t ≫ iT ∈ (center G).carrier _)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) (lam : characterLattice p.torus)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (x : S →ₐ[k] K) (hx : Function.Injective x)
    (l : A →ₐ[k] B) (hl : Function.Injective l) (i : K →ₐ[k] B) (h : ∀ s, l (y s) = i (x s)) :
    evaluation p.rootDatum y ((j.app _ a).val (.ofAdd lam)) = (SplitCharacterPoint.value lam t : A) := by
  apply hl
  obtain ⟨a', ha', he⟩ := center_diagonal_map j y a t ha l (i.comp x) h lam
  exact he.trans ((center_at_generic hj hg hχ hε x hx i a' _ (center_image ht l) ha' lam).trans
    (SplitCharacterPoint.value_affineMap l lam t))

private theorem spread {U K : Type u} [CommRing U] [Field K] [Algebra k U] [Algebra k K]
    (x : U →ₐ[k] K) (hx : Function.Injective x) (y : U →ₐ[k] A) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra k D) (u : U →ₐ[k] D)
      (r : A →ₐ[k] D) (s : D →ₐ[k] A), (∀ d, s (u d) = y d) ∧ s.comp r = AlgHom.id k A ∧
      ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (l : D →ₐ[k] E) (i : K →ₐ[k] E),
        Function.Injective l ∧ ∀ d, l (u d) = i (x d) := by
  let s := Algebra.TensorProduct.lift y (AlgHom.id k A) (fun _ _ => Commute.all _ _)
  let l := Algebra.TensorProduct.map x (AlgHom.id k A)
  refine ⟨U ⊗[k] A, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight, s, ?_, ?_, K ⊗[k] A, inferInstance, inferInstance,
    l, Algebra.TensorProduct.includeLeft, ?_, ?_⟩
  · intro d
    simp [s]
  · ext d
    simp [s]
  · exact TensorProduct.map_injective_of_flat_flat x.toLinearMap (AlgHom.id k A).toLinearMap
      hx Function.injective_id
  · intro d
    simp [l]

private theorem center_specialize {x : S →ₐ[k] A}
    {a a' : affinePoints J (testAt p.rootDatum x)} {t : Lie.AffinePoints p.torus.toGrp A}
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left)
    (ha' : (a' ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) : a = a' := by
  have : Mono (φ).hom.hom := (isClosedSubgroup_fibreInclusion b ε).mono_overHom
  apply (cancel_mono (φ).hom.hom).mp
  apply (baseChangePointsEquiv (toralBase k p.rootDatum).hom G _).injective
  exact Over.OverMorphism.ext (ha.trans ha'.symm)

private theorem specialize_diagonal (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    (y : S →ₐ[k] A) (a : affinePoints J (testAt p.rootDatum y))
    (t : Lie.AffinePoints p.torus.toGrp A)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) (lam : characterLattice p.torus)
    (u : S →ₐ[k] B) (r : A →ₐ[k] B) (s : B →ₐ[k] A) (hs : ∀ z, s (u z) = y z)
    (hsr : s.comp r = AlgHom.id k A) (d : affinePoints J (testAt p.rootDatum u))
    (hd : (d ≫ (φ).hom.hom).left ≫ πG = (Lie.affineMap p.torus.toGrp r t ≫ iT).left)
    (he : evaluation p.rootDatum u ((j.app _ d).val (.ofAdd lam)) =
      (SplitCharacterPoint.value lam (Lie.affineMap p.torus.toGrp r t) : B)) :
    evaluation p.rootDatum y ((j.app _ a).val (.ofAdd lam)) = (SplitCharacterPoint.value lam t : A) := by
  obtain ⟨a', ha', he'⟩ := center_diagonal_map j u d (Lie.affineMap p.torus.toGrp r t) hd s y hs lam
  have htr : Lie.affineMap p.torus.toGrp s (Lie.affineMap p.torus.toGrp r t) = t := by
    rw [← Lie.affineMap_comp, hsr, Lie.affineMap_id]
  rw [htr] at ha'
  have haa := center_specialize (x := y) (a := a') (a' := a) (t := t) ha' ha
  subst a'
  exact he'.symm.trans ((congrArg s (he.trans (SplitCharacterPoint.value_affineMap r lam t))).trans
    (DFunLike.congr_fun hsr _))

set_option maxHeartbeats 2100000 in
private theorem center_diagonal (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (y : S →ₐ[k] A) (a : affinePoints J (testAt p.rootDatum y))
    (t : Lie.AffinePoints p.torus.toGrp A) (ht : t ≫ iT ∈ (center G).carrier _)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) (lam : characterLattice p.torus) :
    evaluation p.rootDatum y ((j.app _ a).val (.ofAdd lam)) = (SplitCharacterPoint.value lam t : A) := by
  obtain ⟨K, _, _, _, x, hx⟩ := generic_point (p := p)
  obtain ⟨D, _, _, u, r, s, hs, hsr, E, _, _, l, i, hl, hu⟩ := spread x hx y
  let := (u.comp (C).val).toRingHom.toAlgebra
  have : IsScalarTower k C D := IsScalarTower.of_algebraMap_eq fun z =>
    ((u.comp (C).val).commutes z).symm
  have hr := center_image ht r
  obtain ⟨d, hd⟩ := lift_center (p := p) (ε := ε) hb _ hr
  have he := center_of_injective hj hg hχ hε u d (Lie.affineMap p.torus.toGrp r t) hr hd lam x hx l hl i hu
  exact specialize_diagonal j y a t ha lam u r s hs hsr d hd he

section
variable [Algebra (toralInvariants k p.rootDatum) A] [IsScalarTower k (toralInvariants k p.rootDatum) A]

omit [IsScalarTower k (toralInvariants k p.rootDatum) A] in
private theorem center_cover (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (a : affinePoints J (CommAlgCat.of C A))
    (t : Lie.AffinePoints p.torus.toGrp A) (ht : t ≫ iT ∈ (center G).carrier _)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) (lam : characterLattice p.torus)
    (x : S →ₐ[k] B) (l : A →ₐ[k] B) (hl : ∀ c : C, l (algebraMap C A c) = x c.val)
    (e : S ⊗[C] A →+* B) (he : ∀ s d, e (s ⊗ₜ[C] d) = x s * l d) :
    e ((j.app (CommAlgCat.of C A) a).val (.ofAdd lam)) = l (SplitCharacterPoint.value lam t) := by
  let := (x.comp (C).val).toRingHom.toAlgebra
  let f' : A →ₐ[C] B := { l.toRingHom with commutes' := hl }
  let f : CommAlgCat.of C A ⟶ testAt p.rootDatum x := CommAlgCat.ofHom f'
  have h := mapped_projection a x f ha l (fun _ => rfl)
  exact (comparison_evaluation j a x f e he lam).trans
    ((center_diagonal hj hg hb hχ hε x _ _ (center_image ht l) h lam).trans
      (SplitCharacterPoint.value_affineMap l lam t))

set_option synthInstance.maxHeartbeats 100000 in
/-- On a central section, the value of every character is pulled back from the test algebra. -/
theorem IsComparison.center (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (a : affinePoints J (CommAlgCat.of C A))
    (t : Lie.AffinePoints p.torus.toGrp A) (ht : t ≫ iT ∈ (GroupScheme.center G).carrier _)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) (lam : characterLattice p.torus) :
    ((j.app (CommAlgCat.of C A) a).val (.ofAdd lam) : S ⊗[C] A) =
       1 ⊗ₜ[C] (SplitCharacterPoint.value lam t : A) := by
  let : Algebra k (S ⊗[C] A) := ((algebraMap C (S ⊗[C] A)).comp (algebraMap k C)).toAlgebra
  let x : S →ₐ[k] S ⊗[C] A := {
    (Algebra.TensorProduct.includeLeft : S →ₐ[C] S ⊗[C] A).toRingHom with
    commutes' := fun c => (Algebra.TensorProduct.includeLeft : S →ₐ[C] S ⊗[C] A).commutes
      (algebraMap k C c) }
  let l : A →ₐ[k] S ⊗[C] A := {
    (Algebra.TensorProduct.includeRight : A →ₐ[C] S ⊗[C] A).toRingHom with
    commutes' := fun c => by
      rw [IsScalarTower.algebraMap_apply k C A]
      exact (Algebra.TensorProduct.includeRight : A →ₐ[C] S ⊗[C] A).commutes (algebraMap k C c) }
  refine center_cover hj hg hb hχ hε a t ht ha lam x l ?_ (RingHom.id _) ?_
  · intro c
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := S) (B := A) c).symm
  · intro s d
    change s ⊗ₜ[C] d = (s ⊗ₜ[C] (1 : A)) * (1 ⊗ₜ[C] d)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Pullback of the character values of a torus point to a cameral cover. -/
def constantSection (t : Lie.AffinePoints p.torus.toGrp A) :
    Multiplicative (characterLattice p.torus) →* (S ⊗[C] A)ˣ :=
  (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[C] S ⊗[C] A).toMonoidHom).comp
    (SplitCharacterPoint.valueHom t)

theorem IsComparison.center_eq_constantSection (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (a : affinePoints J (CommAlgCat.of C A))
    (t : Lie.AffinePoints p.torus.toGrp A) (ht : t ≫ iT ∈ (GroupScheme.center G).carrier _)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = (t ≫ iT).left) :
    (j.app (CommAlgCat.of C A) a).val = constantSection (p := p) t := by
  apply MonoidHom.ext
  intro lam
  exact Units.ext (hj.center hg hb hχ hε a t ht ha lam.toAdd)

/-- On a section projecting to the centre, the comparison is constant along the cover
and every root takes value one in the full cover ring. -/
theorem IsComparison.center_root (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (a : affinePoints J (CommAlgCat.of C A))
    (z : Lie.AffinePoints G A) (hz : z ∈ (GroupScheme.center G).carrier _)
    (ha : (a ≫ (φ).hom.hom).left ≫ πG = z.left) :
    ∃ t : Lie.AffinePoints p.torus.toGrp A, t ≫ iT = z ∧
      (j.app (CommAlgCat.of C A) a).val = constantSection (p := p) t ∧
      ∀ i : p.rootIndex, (j.app (CommAlgCat.of C A) a).val (.ofAdd (p.rootDatum.root i)) = 1 := by
  obtain ⟨t, ht, h⟩ := (splitRootKernelCenter k G p.torus p.inclusion p.isConnectedReductive
    p.isSplitTorus p.isMaximalTorus _ z).mp hz
  have hc := hj.center_eq_constantSection hg hb hχ hε a t (ht.symm ▸ hz)
    (ha.trans (congrArg Over.Hom.left ht).symm)
  refine ⟨t, ht, hc, fun i => ?_⟩
  have hroot : p.rootDatum.root i ∈ roots p.inclusion := by
    rw [← p.isRootDatum.2.1]
    exact Set.mem_range_self i
  have h1 := h _ hroot
  rw [characterLattice.pointCharacters_apply, map_eq_one_iff _ (Gm.pointsEquiv _ _).injective] at h1
  have h2 : SplitCharacterPoint.value (p.rootDatum.root i) t = 1 := by
    unfold SplitCharacterPoint.value
    rw [h1, map_one]
  rw [hc, constantSection, MonoidHom.comp_apply, SplitCharacterPoint.valueHom_apply]
  rw [show (Multiplicative.ofAdd (p.rootDatum.root i)).toAdd = p.rootDatum.root i from rfl, h2, map_one]

end

end Langlands.Ngo.Cameral
