import Langlands.Endoscopy.GeometricTransfer.ArchUnipotentOrbits
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.IdentityComponentPowers
import Langlands.TraceFormula.GeometricKernel.SemisimplePart
import Langlands.TraceFormula.Local.TwistedCentralizerReductiveProof

/-! # Unipotent representatives in twisted centralizers -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Langlands.GroupScheme Langlands.TraceFormula.GeometricKernel
open scoped SimultaneousTransfer.PointInstances

universe u
section Field
variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {s : rationalPoints G}

theorem exists_centralizer_model (hG : IsConnectedReductive G) (hs : TwistedSemisimple α s) :
    Nonempty (SemisimpleModel α s) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α s).hom
  have : IsClosedImmersion i.hom.hom.left := hc
  have : IsAffineHom Z.X.hom := hc.isAffineHom
  have : Smooth Z.X.hom := affineCartierSmooth F Z hc.isAffineHom (by
    rw [← Over.w i.hom.hom]; infer_instance)
  exact ⟨{ semisimple := hs, Z := Z, i := i, represents := hi }⟩

/-- Every rational unipotent element of the full twisted centralizer comes from
an actual rational unipotent element of its identity component. -/
theorem unipotent_neutral (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
    (A : SemisimpleModel α s) {x : rationalPoints G}
    (hx : x ∈ (rationalTwist α).centralizer s) (hu : unipotentPoint x) :
    ∃ v : rationalPoints (identityComponent A.Z), unipotentPoint v ∧
      rationalPoints.map (identityComponentι A.Z ≫ A.i) v = x := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨hi, hZ⟩ := Langlands.TraceFormula.Local.twistedCentralizerReductive hG ha A
  have : IsAffineHom (identityComponent A.Z).X.hom := hZ.isAffineHom
  have : Smooth (identityComponent A.Z).X.hom := hZ.smooth
  rw [← (schemeCentralizer G α s A.Z A.i A.represents).1] at hx
  obtain ⟨z, hz⟩ := hx
  let i := identityComponentι A.Z ≫ A.i
  let n := IdentityComponent.positivePowerExponent A.Z z
  have hn : 0 < n := IdentityComponent.positivePowerExponent_pos A.Z z
  let y : rationalPoints (identityComponent A.Z) := IdentityComponent.positivePowerPoint A.Z z
  have hy : rationalPoints.map (identityComponentι A.Z) y = z ^ n :=
    IdentityComponent.positivePowerPoint_inclusion A.Z z
  have he : rationalPoints.map i y = x ^ n := by
    rw [rationalPoints_map_comp, hy, map_pow, hz]
  have hu' : IsUnipotentSection (rationalPoints.map i y) :=
    he.symm ▸ IsUnipotentSection.pow' hu n
  have hv : IsUnipotentSection y := by
    obtain ⟨d, ρ, hρ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
    apply isUnipotentSection_of_isClosedSubgroup (ρ.restrict i)
      (JordanComponents.isClosedSubgroup_restrict ρ hρ i hi)
    rw [JordanComponents.rationalMatrix_restrict, ← rationalPoints.map_apply]
    exact hu' d ρ
  obtain ⟨v, ⟨hv', hvy⟩, -⟩ := existsUnique_unipotent_root hv hn
  refine ⟨v, hv', (existsUnique_unipotent_root hu' hn).unique
    ⟨IsUnipotentSection.map_of_hom i hv', ?_⟩ ⟨hu, he.symm⟩⟩
  rw [← map_pow, hvy]

end Field

variable {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {s : rationalPoints G}

/-- Finite unipotent representatives with conjugators in the full twisted centralizer. -/
structure CentralizerRepresentatives (α : G ≅ G) (s : rationalPoints G) where
  reps : Set (rationalPoints G)
  finite : reps.Finite
  inside : ∀ v ∈ reps, v ∈ (rationalTwist α).centralizer s ∧ unipotentPoint v
  covers : ∀ u ∈ (rationalTwist α).centralizer s, unipotentPoint u →
    ∃ v ∈ reps, ∃ g ∈ (rationalTwist α).centralizer s, g⁻¹ * v * g = u

theorem CentralizerRepresentatives.exists_reps (hG : IsConnectedReductive G)
    (ha : FiniteGeometricOuterOrder α) (hs : TwistedSemisimple α s) :
    Nonempty (CentralizerRepresentatives α s) := by
  obtain ⟨A⟩ := exists_centralizer_model hG hs
  obtain ⟨R⟩ := UnipotentRepresentatives.exists_reps
    (Langlands.TraceFormula.Local.twistedCentralizerReductive hG ha A).2
  let i := identityComponentι A.Z ≫ A.i
  have hi (g : rationalPoints (identityComponent A.Z)) :
      rationalPoints.map i g ∈ (rationalTwist α).centralizer s :=
    (schemeCentralizer G α s A.Z A.i A.represents).2.1 ⟨g, rfl⟩
  refine ⟨rationalPoints.map i '' R.reps, R.finite.image _, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hi v, IsUnipotentSection.map_of_hom i (R.inside v hv)⟩
  · intro u hu hu'
    obtain ⟨x, hx, he⟩ := unipotent_neutral hG ha A hu hu'
    obtain ⟨y, hy, g, hg⟩ := R.covers x hx
    refine ⟨_, ⟨y, hy, rfl⟩, _, hi g, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hg]
    exact he

/-- Complete finite semisimple representatives by the unipotent orbits above them. -/
theorem OrbitRepresentatives.ofSemisimple (hG : IsConnectedReductive G)
    (ha : FiniteGeometricOuterOrder α) {O : Set (rationalPoints G)}
    (hs : ∀ s ∈ O, TwistedSemisimple α s) {S : Set (rationalPoints G)}
    (hf : S.Finite) (hi : S ⊆ O)
    (hc : ∀ s ∈ O, ∃ r ∈ S, (rationalTwist α).IsConjugate ⊤ r s) :
    Nonempty (OrbitRepresentatives α O) := by
  classical
  let R (s : rationalPoints G) (h : s ∈ S) :=
    (CentralizerRepresentatives.exists_reps hG ha (hs s (hi h))).some
  refine ⟨S, hf, hi, hs, hc, fun s => if h : s ∈ S then (R s h).reps else ∅, ?_, ?_⟩
  · intro s h
    rw [dite_eq_left h]
    exact (R s h).finite
  · intro s h
    rw [dite_eq_left h]
    exact (R s h).covers

end Langlands.Endoscopy.GeometricTransfer
