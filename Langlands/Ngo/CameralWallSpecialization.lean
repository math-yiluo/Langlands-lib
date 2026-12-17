import Langlands.Ngo.KostantToral
import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.ToralRootPrimeProof
import Langlands.Ngo.LieRegular
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Mathlib.RingTheory.Localization.AtPrime.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
universe u

namespace Langlands.Ngo.Cameral.Wall

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

local notation "S" => toralAlgebra k (characterLattice p.torus)

/-- The point of the Lie scheme obtained by translating the toral direction by a
fixed Lie element, used over the local ring of a root hyperplane. -/
def wallPoint (p : SplitPinning G) (ξ : lieKernel p.torus.toGrp A) (E : Additive (lieKernel G k)) :=
  Lie.vectorPoints G A (toralVector p ξ + Kostant.extend A E)

theorem wallPoint_map (ξ : lieKernel p.torus.toGrp A) (E : Additive (lieKernel G k))
    (f : A →ₐ[k] B) :
    (wallPoint p (lieKernelMap p.torus.toGrp f ξ) E).left =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (wallPoint p ξ E).left := by
  have ht : lieKernelMapLinear G f (toralVector p ξ) =
      toralVector p (lieKernelMap p.torus.toGrp f ξ) := by
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul]
    exact (lieKernelTarget_map p.inclusion f ξ).symm
  have h := Lie.vectorPoints_naturality G f (toralVector p ξ + Kostant.extend A E)
  change Lie.vectorPoints G B (lieKernelMapLinear G f (toralVector p ξ + Kostant.extend A E)) = _ at h
  rw [map_add, ht, Kostant.map_extend] at h
  exact congrArg Over.Hom.left h

/-- The linear form defining a wall is prime and divides only the forms for the
same root and the opposite root. -/
theorem toral_primes (hc : GoodCharacteristic k p.base) :
    (∀ i, Prime (toralLinear k (p.rootDatum.root i))) ∧
    ∀ i j, toralLinear k (p.rootDatum.root i) ∣ toralLinear k (p.rootDatum.root j) ↔
      i = j ∨ p.rootDatum.root i = -p.rootDatum.root j := by
  obtain ⟨I, _, ⟨e⟩⟩ := p.isSplitTorus
  let f : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    CommGroupScheme.isoOfGroupIso e
  let ex : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr f).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let ey : cocharacterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr f).trans (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice p.torus) := Module.Free.of_equiv ex.symm
  let : Module.Finite ℤ (characterLattice p.torus) := Module.Finite.equiv ex.symm
  let : Module.Free ℤ (cocharacterLattice p.torus) := Module.Free.of_equiv ey.symm
  let : Module.Finite ℤ (cocharacterLattice p.torus) := Module.Finite.equiv ey.symm
  have := p.isReduced
  exact toralRootPrime k _ _ _ p.rootDatum p.base hc

/-- At the generic point of the root hyperplane, only the given root and its negative
vanish. Regularity there puts the entire local scheme in the regular open. -/
theorem range_regular_atPrime (hc : GoodCharacteristic k p.base) (i : p.rootIndex)
    (E : Additive (lieKernel G k))
    (hr : ∀ (K : Type u) [Field K] [Algebra k K] (ξ : lieKernel p.torus.toGrp K)
      (x : S →ₐ[k] K), IsToralTangent ξ x → x (toralLinear k (p.rootDatum.root i)) = 0 →
      (∀ j, p.rootDatum.root j ≠ p.rootDatum.root i → p.rootDatum.root j ≠ -p.rootDatum.root i →
        x (toralLinear k (p.rootDatum.root j)) ≠ 0) → ∀ t : Spec (CommRingCat.of K),
        (Lie.vectorPoints G K (toralVector p ξ + Kostant.extend K E)).left t ∈ lieRegular p b)
    {L : Type u} [CommRing L] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
    [(Ideal.span {toralLinear k (p.rootDatum.root i)}).IsPrime]
    [IsLocalization.AtPrime L (Ideal.span {toralLinear k (p.rootDatum.root i)})]
    {ξ : lieKernel p.torus.toGrp L} (hξ : IsToralTangent ξ (IsScalarTower.toAlgHom k S L)) :
    Set.range (Lie.vectorPoints G L (toralVector p ξ + Kostant.extend L E)).left ⊆
      lieRegular p b := by
  let P := Ideal.span {toralLinear k (p.rootDatum.root i)}
  have : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L P
  let K := IsLocalRing.ResidueField L
  let f : L →ₐ[k] K := IsScalarTower.toAlgHom k L K
  let x := f.comp (IsScalarTower.toAlgHom k S L)
  have hvan (s : S) : x s = 0 ↔ s ∈ P := by
    change IsLocalRing.residue L (algebraMap S L s) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff L P]
  have hi := (hvan _).mpr (Ideal.subset_span (Set.mem_singleton (toralLinear k (p.rootDatum.root i))))
  have hj (j : p.rootIndex) (hne : p.rootDatum.root j ≠ p.rootDatum.root i)
      (hneg : p.rootDatum.root j ≠ -p.rootDatum.root i) : x (toralLinear k (p.rootDatum.root j)) ≠ 0 := by
    intro h
    have hd := Ideal.mem_span_singleton.mp ((hvan _).mp h)
    rcases ((toral_primes hc).2 i j).mp hd with he | he
    · exact hne (congrArg p.rootDatum.root he.symm)
    · exact hneg (by rw [he, neg_neg])
  have ht : IsToralTangent (lieKernelMap p.torus.toGrp f ξ) x := by
    obtain ⟨e, he, hmap⟩ := toralTangent k p.torus p.isSplitTorus
    have hx := hξ.unique (he L ξ)
    unfold x
    rw [hx, ← hmap L K f ξ]
    exact he K _
  have h := hr K _ x ht hi hj (IsLocalRing.closedPoint K)
  change (wallPoint p (lieKernelMap p.torus.toGrp f ξ) E).left (IsLocalRing.closedPoint K) ∈ _ at h
  have he : Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint K) =
      IsLocalRing.closedPoint L := IsLocalRing.comap_closedPoint (IsLocalRing.residue L)
  erw [wallPoint_map, Scheme.Hom.comp_apply, he] at h
  rintro _ ⟨t, rfl⟩
  have ht' := IsLocalRing.specializes_closedPoint (R := L) (t : PrimeSpectrum L)
  have ho : IsOpen (X := PrimeSpectrum L) ((wallPoint p ξ E).left ⁻¹' (lieRegular p b : Set _)) :=
    (lieRegular p b).isOpen.preimage (wallPoint p ξ E).left.continuous
  exact ht'.mem_open ho h

end Langlands.Ngo.Cameral.Wall
