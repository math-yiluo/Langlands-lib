import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation

/-! # Ambient central characters of normalized induction and Jacquet restriction -/

namespace Langlands.ClosedSemidirect

open CategoryTheory Classification

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] (T : Triple G)

/-- The ambient centre viewed inside a Levi that contains it. -/
def Triple.centerInLevi (hM : Subgroup.center G ≤ T.M) : Subgroup.center G →* T.M :=
  Subgroup.inclusion hM

variable [LocallyCompactSpace G] [IsTopologicalGroup G]

private theorem halfModulus_center (hM : Subgroup.center G ≤ T.M) (z : Subgroup.center G) :
    T.halfModulus (T.centerInLevi hM z) = 1 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hm : T.modulus (T.centerInLevi hM z) = 1 :=
    SiegelSetMeasure.closedNormalizerCharacter_eq_one_of_commute T.closed_U
      ⟨z, T.normalizes (hM z.property)⟩ (fun g _ => (Subgroup.mem_center_iff.mp z.property g).symm)
  apply Units.ext
  rw [T.halfModulus_apply, hm]
  simp

variable {T} (χ : Character T) (hM : Subgroup.center G ≤ T.M)
  (ω : Subgroup.center G →* ℂˣ)

/-- Smooth normalized induction retains the action of the ambient centre on the inducing
representation. -/
theorem Character.normalizedInduction_hasCentralCharacter
    (V : SmoothRep.{0, uG, uV} ℂ T.M)
    (hV : HasScalarCharacter V.representation (T.centerInLevi hM) ω) :
    (χ.normalizedInductionFunctor.obj V).HasCentralCharacter ω := by
  intro z f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change χ.eval T.halfModulus V.representation
      ((χ.normalizedInductionFunctor.obj V).representation (z : G) f) x =
    (ω z : ℂ) • χ.eval T.halfModulus V.representation f x
  rw [χ.normalizedInductionFunctor_obj_apply, Subgroup.mem_center_iff.mp z.property x]
  have h := χ.normalizedInductionFunctor_covariant_P V f (T.sectionM (T.centerInLevi hM z)) x
  rw [χ.inflation_sectionM, T.projection_sectionM, halfModulus_center T hM z] at h
  simpa only [show (T.sectionM (T.centerInLevi hM z) : G) = z.val from rfl,
    Units.val_one, mul_one, one_smul, hV z] using h

omit [IsTopologicalGroup G] in
/-- The normalized radical coinvariants retain the action of the ambient centre. -/
theorem Character.normalizedLocalization_hasScalarCharacter [NonarchimedeanGroup G]
    (V : SmoothRep.{0, uG, uV} ℂ G) (hV : V.HasCentralCharacter ω) :
    HasScalarCharacter (χ.normalizedLocalizationFunctor.obj V).representation
      (T.centerInLevi hM) ω := by
  intro z w
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective V.representation T.U χ.theta w
  have hm : T.inverseHalfModulus (T.centerInLevi hM z) = 1 := by
    rw [T.inverseHalfModulus_eq_inv, MonoidHom.inv_apply, halfModulus_center T hM z, inv_one]
  rw [χ.normalizedLocalizationFunctor_obj_apply, hm, Units.val_one, one_smul]
  change Jacquet.Localization.mk V.representation T.U χ.theta (V.representation (z : G) v) = _
  rw [hV z, map_smul]
  rfl

end Langlands.ClosedSemidirect

namespace Langlands.KazhdanPatterson

open CategoryTheory Classification
open ClosedSemidirect (Triple trivialRadicalCharacter)
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u uV

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
  (ω : Subgroup.center σ.Extension →* ℂˣ)

/-- Normalized induction of a genuine representation preserves its ambient central character. -/
theorem kpNormalizedInduction_hasCentralCharacter
    (τ : KPGenuineLeviSmoothRep.{uV, u} σ D.topology ε B)
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      HasScalarCharacter τ.obj.representation (Subgroup.inclusion (center_le_leviPreimage B σ)) ω) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpNormalizedInduction σ D hn ε B).obj τ).obj.HasCentralCharacter ω := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact (trivialRadicalCharacter (kpParabolicTriple σ D hn B)).normalizedInduction_hasCentralCharacter
    (center_le_leviPreimage B σ) ω τ.obj hτ

/-- Normalized Jacquet restriction preserves the action of the ambient centre on a genuine
representation. -/
theorem kpNormalizedJacquet_hasAmbientCentralCharacter
    (V : KPGenuineSmoothRep.{uV, u} σ D.topology ε)
    (hV : letI : TopologicalSpace σ.Extension := D.topology
      V.obj.HasCentralCharacter ω) :
    letI : TopologicalSpace σ.Extension := D.topology
    HasScalarCharacter ((kpNormalizedJacquet σ D hn ε B).obj V).obj.representation
      (Subgroup.inclusion (center_le_leviPreimage B σ)) ω := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact (trivialRadicalCharacter (kpParabolicTriple σ D hn B)).normalizedLocalization_hasScalarCharacter
    (center_le_leviPreimage B σ) ω V.obj hV

end Cover

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε}
  {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {V : letI := (D Δ.degree).topology;
    GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε}

/-- A segment socle has the ambient character of its inducing tensor. -/
theorem IsKPSegmentSocle.hasCentralCharacter
    (h : IsKPSegmentSocle hn hA K H c D ε Δ ω V) :
    letI := (D Δ.degree).topology
    V.obj.HasCentralCharacter ω := by
  let : TopologicalSpace _ := (D Δ.degree).topology
  obtain ⟨_, τ, hτ, hZ⟩ := h
  let σ := (K Δ.degree).pointwiseMul (determinantTwist H c)
  let X := ((kpNormalizedInduction σ (D Δ.degree) hn ε Δ.shape).obj τ).obj
  have hI : X.HasCentralCharacter ω :=
    kpNormalizedInduction_hasCentralCharacter σ (D Δ.degree) hn ε Δ.shape ω τ hτ.2.1
  change IsIrreducibleSocle X.representation V.obj.representation at hZ
  obtain ⟨_, j, hj, _⟩ := hZ
  intro z v
  exact hj ((j.isIntertwining _ _ z.val v).trans
    ((hI z (j v)).trans (map_smul j (ω z : ℂ) v).symm))

set_option maxHeartbeats 1000000 in
/-- A segment head has the ambient character of its inducing tensor. -/
theorem IsKPSegmentHead.hasCentralCharacter
    (h : IsKPSegmentHead hn hA K H c D ε Δ ω V) :
    letI := (D Δ.degree).topology
    V.obj.HasCentralCharacter ω := by
  let : TopologicalSpace _ := (D Δ.degree).topology
  obtain ⟨_, τ, hτ, hL⟩ := h
  let σ := (K Δ.degree).pointwiseMul (determinantTwist H c)
  let X := ((kpNormalizedInduction σ (D Δ.degree) hn ε Δ.shape).obj τ).obj
  have hI : X.HasCentralCharacter ω :=
    kpNormalizedInduction_hasCentralCharacter σ (D Δ.degree) hn ε Δ.shape ω τ hτ.2.1
  change IsIrreducibleHead X.representation V.obj.representation at hL
  obtain ⟨_, q, hq, _⟩ := hL
  intro z w
  obtain ⟨v, hv⟩ := hq w
  calc
    V.obj.representation z.val w = V.obj.representation z.val (q v) :=
      congrArg (V.obj.representation z.val) hv.symm
    _ = q (X.representation z.val v) := (q.isIntertwining _ _ z.val v).symm
    _ = q ((ω z : ℂ) • v) := congrArg q (hI z v)
    _ = (ω z : ℂ) • q v := map_smul q (ω z : ℂ) v
    _ = (ω z : ℂ) • w := congrArg ((ω z : ℂ) • ·) hv

end Segment

end Langlands.KazhdanPatterson
