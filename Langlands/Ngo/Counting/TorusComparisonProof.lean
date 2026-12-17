import Langlands.Ngo.Counting.TorusComparison
import Langlands.Ngo.Counting.InertiaCriterionProof
import Langlands.Ngo.Counting.FrobeniusCoinvariantsProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Frobenius evaluation for a torus via the order of first cohomology -/

namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj _root_.Topology
open GroupTheory Endoscopy.LocalDuality Representation

universe u v w

set_option maxHeartbeats 900000

section Orbits

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Each point of an affine smooth group is fixed over a finite extension. -/
theorem pointOrbit_locallyConstant (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (g : affinePoints G (CommAlgCat.of F K)) :
    IsLocallyConstant (fun σ : Gal(K/F) => σ • g) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : PUnit.{u+1} => GaloisPoint.coordinates F G K g)
  have hnear : {τ : Gal(K/F) | τ • g = g} ∈ 𝓝 1 := by
    refine (krullTopology_mem_nhds_one_iff F K _).mpr ⟨E, hE, fun τ hτ => ?_⟩
    change GaloisPoint.conjugate F K G τ g = g
    apply (GaloisPoint.coordinates F G K).injective
    ext a
    rw [GaloisPoint.coordinates_conjugate]
    exact DFunLike.congr_fun (hfix τ hτ PUnit.unit) a
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hcont : Continuous (fun τ : Gal(K/F) => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Filter.Tendsto (fun τ : Gal(K/F) => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto σ
  have he : ∀ᶠ τ in 𝓝 σ, (σ⁻¹ * τ) • g = g := ht hnear
  refine he.mono fun τ hτ => ?_
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (σ • ·) hτ

/-- Cocharacters descend to a finite Galois splitting field, on which the
restriction of the Galois automorphism varies locally constantly. -/
theorem cocharacter_finite_locallyConstant (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) :
    Module.Finite ℤ (cocharacterLattice (baseChanged F K T)) ∧
      ∀ m, IsLocallyConstant (fun g => torusAction F K T g m) := by
  obtain ⟨E, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let i : E →ₐ[F] K := IsSepClosed.lift
  let : Algebra E K := i.toRingHom.toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  have hsK : IsSplitTorus (baseChanged F K T).toGrp := hs.baseChange_fieldTower F E K T.toGrp
  refine ⟨hsK.finite_cocharacterLattice, fun m => ?_⟩
  obtain ⟨x, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E K T hs).2 m
  have hres : IsLocallyConstant (fun σ : Gal(K/F) => σ.restrictNormal E) :=
    (IsLocallyConstant.of_discrete (id : Gal(E/F) → Gal(E/F))).comp_continuous
      (BrauerComparison.normalKrullRestriction F E K).continuous
  have heq (σ : Gal(K/F)) : torusAction F K T σ (cocharacterLattice.towerExtension F E K T x) =
      cocharacterLattice.towerExtension F E K T (torusAction F E T (σ.restrictNormal E) x) :=
    (cocharacterLattice.towerExtension_galois F E K T hs (σ.restrictNormal E) σ
      (fun y => (σ.restrictNormal_commutes E y).symm) x).symm
  simp_rw [heq]
  exact hres.comp (fun τ => cocharacterLattice.towerExtension F E K T (torusAction F E T τ x))

end Orbits

/-- Local duality gives the order of first cohomology. The component map
identifies this order with that of the torsion twists, so the inertia criterion
and the unramified comparison apply. -/
theorem torusComparison : TorusComparisonStatement.{u,v,w} := by
  intro F K _ _ _ _ _ _ _ T hT I _ Fr hFr A U ρ hr R _ σ j hj hej hper P _ s φ hf he hp hl
    L C sC hC q hq heq hlq
  have ha : ∀ a : A, IsLocallyConstant (fun g : Gal(K/F) => g • a) := by
    have hG := hT.isConnectedReductive_of_fieldSplitting
    have : IsAffineHom T.toGrp.X.hom := hG.isAffineHom
    have : Smooth T.toGrp.X.hom := hG.smooth
    exact pointOrbit_locallyConstant F K T.toGrp
  obtain ⟨hfg, ho⟩ := cocharacter_finite_locallyConstant F K T hT
  have : Group.FG C := by
    exact AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp
      (Coinvariants.instFinite (L.comp I.subtype)))
  obtain ⟨_, ⟨_, et, _⟩, _⟩ := frobeniusCoinvariants _ I Fr hFr _ L
    ho sC hC P s q hq heq hlq
  obtain ⟨hfin, _, ⟨d, _, _⟩, _⟩ := (torusDuality F K T hT).1
  have htr : TrivialOnInertia I A :=
    (inertiaCriterion _ I Fr hFr A ha ρ hr R σ j hj hej hper P s φ hf he hp hl).mpr
      (Nat.card_congr (d.trans et.symm).toEquiv).le
  exact ⟨htr, unramifiedComparison _ I Fr hFr A ha htr ρ hr R σ j hj hej hper P s φ hf he hp hl⟩

end Langlands.Ngo.Counting
