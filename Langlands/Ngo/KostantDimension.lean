import Langlands.Ngo.KostantSmooth
import Langlands.Ngo.ToralQuotientProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.GroupScheme.HomogeneousQuotientDimension
import Langlands.GroupScheme.Reductive.ReductiveFibreIrreducibility
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.ReducedBaseSmooth.DimensionBridge
import Langlands.GroupScheme.StabilizerDimensionProof
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.SectionOrbitStabilizerProof
import Langlands.AlgebraicGeometry.FiniteTypeDomainDimension

/-! # Relative dimension and stabilizers of the section orbit -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.ReducedBaseSmooth
open Langlands.AlgebraicGeometry

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum} {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

private theorem smooth_dim_algSpec (A : Type u) [CommRing A] [Algebra k A] [IsDomain A]
    (hs : Smooth ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom)
    (n : ℕ) (hd : ringKrullDim A = n) :
    SmoothOfRelativeDimension n ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom := by
  let X := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))
  have : IrreducibleSpace X.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum A))
  obtain ⟨m, hm⟩ := smoothConnectedRelativeDimension _ _ X.hom hs inferInstance
  have he : (n : WithBot ℕ∞) = m := by
    rw [← hd, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact topologicalKrullDim_eq_of_smoothOfRelativeDimension k X.left X.hom m
  have hnm : n = m := by exact_mod_cast he
  exact hnm.symm ▸ hm

open P2MW.S_AlgebraicGeometry_exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one.P2mNormOpen in
private theorem smooth_dim_vectorScheme [Smooth G.X.hom] :
    SmoothOfRelativeDimension (dimension G) (vectorScheme G).hom := by
  have : Module.Finite k (identityCotangent G) := finite_identityCotangent G
  apply smooth_dim_algSpec (functionAlgebra G) (smooth_lie_vectorScheme G)
  let e := SymmetricAlgebra.equivMvPolynomial (Module.finBasis k (identityCotangent G))
  have he : dimension G = Module.finrank k (identityCotangent G) := by
    exact (kernelIdentityCotangentDualEquiv G).finrank_eq.trans Subspace.dual_finrank_eq
  rw [he, ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ringKrullDim_mvPolynomial_fin]

open P2MW.S_AlgebraicGeometry_exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one.P2mNormOpen in
private theorem toralInvariants_dim (p : SplitPinning G) :
    ringKrullDim (toralInvariants k p.rootDatum) =
      (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) := by
  obtain ⟨hfree, hfinite⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus
  have : Finite p.rootDatum.weylGroup := finite_weylGroup p.rootDatum
  have hf := toralAlgebra_finite k _ _ _ p.rootDatum
  let e := SymmetricAlgebra.equivMvPolynomial ((Module.finBasis ℤ (characterLattice p.torus)).baseChange k)
  refine (ringKrullDim_eq_of_ringHom_isIntegral_of_injective
    (algebraMap (toralInvariants k p.rootDatum) (toralAlgebra k (characterLattice p.torus)))
    (RingHom.finite_algebraMap.mpr hf).to_isIntegral Subtype.val_injective).trans ?_
  exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans (ringKrullDim_mvPolynomial_fin _ _)

/-- The section orbit has relative dimension the rank. -/
theorem sectionOrbit_relativeDimension (hε : IsKostantSection p χ ε)
    (hs : Smooth (sectionOrbit b ε).left) :
    SmoothOfRelativeDimension (Module.finrank ℤ (characterLattice p.torus))
      (sectionOrbit b ε).left := by
  have hG := p.isConnectedReductive.smooth
  have := p.isConnectedReductive.isReductive.geometricallyIrreducible
  obtain ⟨hfree, hfinite⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus
  let C := toralBase k p.rootDatum
  let X := G.X ⊗ C
  let r := Module.finrank ℤ (characterLattice p.torus)
  have : IrreducibleSpace C.left := inferInstanceAs (IrreducibleSpace
    (PrimeSpectrum (toralInvariants k p.rootDatum)))
  have : IrreducibleSpace X.left := inferInstanceAs (IrreducibleSpace (pullback G.X.hom C.hom : Scheme.{u}))
  obtain ⟨d, hd⟩ := smoothConnectedRelativeDimension _ _ G.X.hom hG p.isConnectedReductive.connectedSpace
  have he := dimension_eq_of_smoothOfRelativeDimension G hd
  have hV := smooth_dim_vectorScheme (G := G)
  rw [he] at hV
  have hC : SmoothOfRelativeDimension r C.hom :=
    smooth_dim_algSpec (toralInvariants k p.rootDatum) hε.smooth_base _ (toralInvariants_dim p)
  obtain ⟨n, hn⟩ := smoothConnectedRelativeDimension X.left _ (sectionOrbit b ε).left hs inferInstance
  have h₁ : SmoothOfRelativeDimension (n + d) X.hom := by
    rw [← Over.w (sectionOrbit b ε)]
    exact smoothOfRelativeDimension_comp _ _ _ _
  have h₂ : SmoothOfRelativeDimension (r + d) X.hom := by
    change SmoothOfRelativeDimension (r + d) (pullback.fst G.X.hom C.hom ≫ G.X.hom)
    exact smoothOfRelativeDimension_comp _ _ _ _
  have heq : ((n + d : ℕ) : WithBot ℕ∞) = ((r + d : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension k X.left X.hom (n + d)).symm.trans
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension k X.left X.hom (r + d))
  have heq' : n + d = r + d := by exact_mod_cast heq
  rw [Nat.add_right_cancel heq'] at hn
  exact hn

open Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestriction
  (isPullback_conjMap topologicalKrullDim_fiber_of_isPullback)
open scoped CategoryTheory.MonObj

/-- Conjugating the stabilizer does not change the dimension of its fibre. -/
theorem dim_stab_act {S : Scheme.{u}} {H : GroupScheme S} {Y T : Over S}
    [LocallyOfFiniteType H.X.hom] (a : SchemeAction H Y) (g : T ⟶ H.X) (x : T ⟶ Y) (t : T.left) :
    topologicalKrullDim ((stabProj a).left.fiber ((a.act g x).left t)) =
      topologicalKrullDim ((stabProj a).left.fiber (x.left t)) := by
  have : LocallyOfFiniteType ((Over.forget _).map (stabProj a)) :=
    inferInstanceAs (LocallyOfFiniteType (stabProj a).left)
  let q := (lift g x).left t
  have h₁ := topologicalKrullDim_fiber_of_isPullback
    ((isPullback_conjMap a).map (Over.forget _)) q
  have h₂ := topologicalKrullDim_fiber_of_isPullback
    ((IsPullback.of_hasPullback (stabProj a) (snd H.X Y)).map (Over.forget _)) q
  have hq : (snd H.X Y).left q = x.left t := congrArg (fun f => f.left t) (lift_snd g x)
  rw [← hq]
  exact h₁.symm.trans h₂

/-- Over the section the stabilizer and the orbit map have the same fibre dimensions. -/
theorem dim_stab_section (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left)
    (c : (toralBase k p.rootDatum).left) :
    topologicalKrullDim ((stabProj b).left.fiber (ε.left c)) =
      (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) := by
  have := p.isConnectedReductive.smooth
  let C := toralBase k p.rootDatum
  let f := (sectionOrbit b ε).left
  let n := Module.finrank ℤ (characterLattice p.torus)
  have : LocallyOfFiniteType ((Over.forget _).map (stabProj b)) :=
    inferInstanceAs (LocallyOfFiniteType (stabProj b).left)
  have : LocallyOfFiniteType ((Over.forget _).map (sectionOrbit b ε)) :=
    inferInstanceAs (LocallyOfFiniteType f)
  have h₁ := topologicalKrullDim_fiber_of_isPullback
    ((IsPullback.of_hasPullback (stabProj b) ε).map (Over.forget _)) c
  have h₂ := topologicalKrullDim_fiber_of_isPullback
    ((isPullback_sectionStabIncl b χ ε (hχ.adjoint_hom b hb) hε.1).map (Over.forget _)) c
  refine (h₁.symm.trans h₂).trans ?_
  have hdim : SmoothOfRelativeDimension n f := sectionOrbit_relativeDimension hε hs
  have : SmoothOfRelativeDimension n (f.fiberToSpecResidueField (ε.left c)) :=
    inferInstanceAs (SmoothOfRelativeDimension n (pullback.snd f _))
  have : Nonempty (f.fiber (ε.left c)) := by
    have hi : lift (1 : C ⟶ G.X) (𝟙 C) ≫ sectionOrbit b ε = ε := by
      rw [sectionOrbit, b.naturality, lift_fst, lift_snd_assoc, Category.id_comp, b.act_one]
    have he : f ((lift (1 : C ⟶ G.X) (𝟙 C)).left c) = ε.left c := congrArg (fun a => a.left c) hi
    rw [← he]
    exact ⟨f.asFiber _⟩
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension _ _
    (f.fiberToSpecResidueField (ε.left c)) n

/-- The entire smooth image satisfies the rank condition, hence belongs to its interior. -/
theorem range_sectionOrbit_subset (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left) :
    Set.range (sectionOrbit b ε).left ⊆ (lieRegular p b : Set _) := by
  have := p.isConnectedReductive.smooth
  apply interior_maximal _ (sectionOrbit b ε).left.isOpenMap.isOpen_range
  rintro _ ⟨x, rfl⟩
  exact (dim_stab_act b _ _ x).trans (dim_stab_section hb hχ hε hs
    ((snd G.X (toralBase k p.rootDatum)).left x))

end Langlands.Ngo
