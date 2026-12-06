import Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionStatement
import Langlands.Covering.KazhdanPatterson.KPTorusInductionRank
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesGeometry
import Langlands.Representation.Whittaker.CompactOpenLocalization
import Langlands.Representation.Whittaker.LocalizationDual
import Langlands.Representation.Jacquet.LocalizationFiltrationCollapseProof
import Langlands.Representation.Jacquet.LocalizationTransport
import Langlands.Representation.Geometric.ClosedSubgroupMackeyProof
import Langlands.Representation.Geometric.CompactSmoothComparison
import Langlands.Representation.Geometric.CosetOrbitHomeomorph

/-! # Proof of the dimension formula for Whittaker functionals on a genuine principal series -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open Geometric Jacquet.Localization

attribute [local instance] trivialCoefficientAction

universe u uG uV

section Generic

/-- A character with open kernel has locally constant complex values. -/
theorem isLocallyConstant_of_isOpen_ker {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G)) :
    IsLocallyConstant (fun g => (θ g : ℂ)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  refine ⟨(fun x : G => g⁻¹ * x) ⁻¹' (θ.ker : Set G),
    hθ.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp
  · intro x hx
    have hx' : θ (g⁻¹ * x) = 1 := hx
    have h : (θ g)⁻¹ * θ x = 1 := by
      simpa only [map_mul, map_inv] using hx'
    exact congrArg Units.val (inv_mul_eq_one.mp h).symm

/-- Over a trivial group, the character relations vanish. -/
theorem relations_top_eq_bot_of_subsingleton {H : Type uG} [Group H] [Subsingleton H]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (θ : (⊤ : Subgroup H) →* ℂˣ) : relations ρ (⊤ : Subgroup H) θ = ⊥ := by
  refine (Submodule.span_eq_bot).mpr ?_
  rintro _ ⟨⟨h, v⟩, rfl⟩
  have h1 : h = 1 := Subsingleton.elim _ _
  subst h1
  simp

/-- The radical of a closed decomposition acts trivially through the normalized covariance of
the trivial radical character. -/
theorem trivialRadicalCharacter_covariance_apply_of_mem {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (T : ClosedSemidirect.Triple G) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ T.M V) (p : T.P) (hp : (p : G) ∈ T.U) (v : V) :
    (ClosedSemidirect.trivialRadicalCharacter T).covariance T.halfModulus ρ p v = v := by
  have hinf : (ClosedSemidirect.trivialRadicalCharacter T).inflation p = 1 := rfl
  rw [ClosedSemidirect.Character.covariance_apply, hinf, (T.projection_eq_one_iff p).mpr hp,
    map_one, map_one, Units.val_one, one_mul, one_smul, Module.End.one_apply]

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]

/-- Localization onto the compact induction on one orbit, with existence of lifts
having prescribed restrictions to the orbit. -/
structure SmoothInducedOrbitLocalization (P U : Subgroup G) (w : G)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ P V)
    (θ : U →* ℂˣ) where
  equiv :
    let H := orbitStabilizer P U w
    let τ := ρ.comp (stabilizerToInducing P U w)
    Coinvariants (Induction.smoothInduced P ρ) U θ ≃ₗ[ℂ]
      Coinvariants (Induction.compactInduced H τ) (⊤ : Subgroup U)
        (θ.comp (⊤ : Subgroup U).subtype)
  lift_compact :
    let H := orbitStabilizer P U w
    let τ := ρ.comp (stabilizerToInducing P U w)
    let η := θ.comp (⊤ : Subgroup U).subtype
    ∀ g : Induction.CompactFunctions H τ, ∃ f : Induction.SmoothFunctions P ρ,
      equiv (mk _ U θ f) = mk _ (⊤ : Subgroup U) η g ∧
      ∀ q : U, Induction.eval H τ g.val q = Induction.eval P ρ f (w⁻¹ * (q : G))

/-- Localization onto the unique surviving cell, with lifts of compactly induced
functions that realize the equivalence by restriction to the cell. -/
def smoothInducedSurvivingOrbitEquiv (P U : Subgroup G) (hP : IsClosed (P : Set G))
    (hU : IsClosed (U : Set G)) [CompactSpace (Induction.LeftQuotient P)]
    (hBasis : ∀ O : Set U, IsOpen O → (1 : U) ∈ O →
      ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ (K : Set U) ⊆ O)
    (hCover : ∀ g : U, ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ g ∈ K)
    (hlim : IsLimitOfCompactSubgroups (⊤ : Subgroup U)) (θ : Induction.SmoothCharacter ℂ U)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ P V) (hρ : IsSmooth ρ)
    {m : ℕ} (s : OrderedDoubleCosets P U m) (j : Fin m)
    (hvanish : ∀ i, i ≠ j → ∃ x : orbitStabilizer P U (s.representative i),
      (∀ v, ρ (stabilizerToInducing P U (s.representative i) x) v = v) ∧
        θ.toMonoidHom x.val ≠ 1) :
    SmoothInducedOrbitLocalization P U (s.representative j) ρ θ.toMonoidHom := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let A : SmoothRep.{0, uG, uV} ℂ P := SmoothRep.of ρ hρ
  let θU := θ.toMonoidHom
  let ambient := (restrictedCompactInduction (R := ℂ) P U).obj A
  let sf := s.supportFiltration (R := ℂ)
  let fs : ObjectRepFiltration ambient m :=
    ObjectRepFiltration.ofSubrepresentations (fun k => (sf.step k).obj A)
      (sf.monotone A) (sf.zero A) (sf.top A)
  let e (i : Fin m) :=
    cosetOrbitHomeomorph P U (s.representative i) hP hU (s.cosetOrbit_isLocallyClosed i)
  have he (i : Fin m) :=
    cosetOrbitHomeomorph_mk P U (s.representative i) hP hU (s.cosetOrbit_isLocallyClosed i)
  let orbitIso (i : Fin m) :=
    s.supportGradedOrbitIsoOfExtension closedOrbitSectionExtension hP hU i (e i) (he i)
  let er (i : Fin m) := Representation.equivOfIso ((orbitIso i).app A)
  let pieceρ (i : Fin m) := ρ.comp (stabilizerToInducing P U (s.representative i))
  have hvanish' (i : Fin m) (hi : i ≠ j) :
      Subsingleton (Coinvariants (fs.gradedRepresentation i).ρ
        (⊤ : Subgroup U) (θU.comp (⊤ : Subgroup U).subtype)) := by
    have hsmooth : IsSmooth (pieceρ i) := by
      apply isSmooth_comp _ _ hρ
      exact ((continuous_const.mul
        (continuous_subtype_val.comp continuous_subtype_val)).mul
          continuous_const).subtype_mk _
    obtain ⟨ec⟩ := Whittaker.compactLocalization_of_compactOpenSubgroups hBasis hCover
      (orbitStabilizer P U (s.representative i))
      (isClosed_orbitStabilizer P U (s.representative i) hP) (pieceρ i) hsmooth θ
    obtain ⟨x, hxρ, hxθ⟩ := hvanish i hi
    have := subsingleton_of_trivial_action (pieceρ i)
      (⊤ : Subgroup (orbitStabilizer P U (s.representative i)))
      ((θU.comp (orbitStabilizer P U (s.representative i)).subtype).comp
        (⊤ : Subgroup (orbitStabilizer P U (s.representative i))).subtype)
      ⟨x, trivial⟩ hxρ hxθ
    let eqi := (representationEquiv (⊤ : Subgroup U)
      (θU.comp (⊤ : Subgroup U).subtype) (er i)).trans ec
    exact ⟨fun a b => eqi.injective (Subsingleton.elim _ _)⟩
  have hambient : IsSmooth ambient.ρ :=
    isSmooth_comp U.subtype continuous_subtype_val (Induction.compactInduced_smooth P ρ)
  let hθ := isLocallyConstant_of_isOpen_ker θU θ.isOpen_ker
  let ecollapse := localizedSurvivingGradedEquiv hlim θU hθ ambient hambient fs j hvanish'
  let ecomp := Representation.equivOfIso
    ((rawRestrictedCompactSmoothIso (R := ℂ) P U).app A.obj)
  let eambient :=
    (representationEquiv (⊤ : Subgroup U) (θU.comp (⊤ : Subgroup U).subtype) ecomp).trans
      (restrictionEquiv (Induction.smoothInduced P ρ) U θU)
  let eorbit := representationEquiv (⊤ : Subgroup U) (θU.comp (⊤ : Subgroup U).subtype) (er j)
  refine ⟨eambient.symm.trans (ecollapse.trans eorbit), ?_⟩
  dsimp only
  intro g
  obtain ⟨f, hfg⟩ :=
    s.supportStepOrbitRestriction_surjective closedOrbitSectionExtension hP hU j (e j) (he j) A g
  refine ⟨ecomp f.val, ?_, ?_⟩
  · let v : (fs.subrepresentation j.succ).toSubmodule := f
    let η := θU.comp (⊤ : Subgroup U).subtype
    let x := mk ambient.ρ ⊤ η v.val
    calc
      _ = eorbit (ecollapse (eambient.symm (eambient x))) := rfl
      _ = eorbit (ecollapse x) :=
        congrArg (fun y => eorbit (ecollapse y)) (eambient.symm_apply_apply x)
      _ = eorbit (mk (fs.gradedRepresentation j).ρ ⊤ η ((fs.gradedProjection j).hom v)) :=
        congrArg eorbit (localizedSurvivingGradedEquiv_mk hlim θU hθ
          ambient hambient fs j hvanish' v)
      _ = _ := congrArg (mk _ ⊤ η) hfg
  · intro q
    rw [← hfg]
    rfl

/-- Character localization of smooth induction along a Mackey filtration with a
single surviving cell of trivial stabilizer. -/
theorem coinvariants_smoothInduced_of_openCell (P U : Subgroup G) (hP : IsClosed (P : Set G))
    (hU : IsClosed (U : Set G)) [CompactSpace (Induction.LeftQuotient P)]
    (hBasis : ∀ O : Set U, IsOpen O → (1 : U) ∈ O →
      ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ (K : Set U) ⊆ O)
    (hCover : ∀ g : U, ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ g ∈ K)
    (hlim : IsLimitOfCompactSubgroups (⊤ : Subgroup U)) (θ : Induction.SmoothCharacter ℂ U)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ P V) (hρ : IsSmooth ρ)
    {m : ℕ} (s : OrderedDoubleCosets P U m) (j : Fin m)
    (hvanish : ∀ i, i ≠ j → ∃ x : orbitStabilizer P U (s.representative i),
      (∀ v, ρ (stabilizerToInducing P U (s.representative i) x) v = v) ∧
        θ.toMonoidHom x.val ≠ 1)
    (hopen : Subsingleton (orbitStabilizer P U (s.representative j))) :
    Nonempty (Coinvariants (Induction.smoothInduced P ρ) U θ.toMonoidHom ≃ₗ[ℂ] V) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let H := orbitStabilizer P U (s.representative j)
  let : Subsingleton H := hopen
  let τ := ρ.comp (stabilizerToInducing P U (s.representative j))
  have hsmooth : IsSmooth τ := by
    apply isSmooth_comp _ _ hρ
    exact ((continuous_const.mul
      (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const).subtype_mk _
  obtain ⟨ec⟩ := Whittaker.compactLocalization_of_compactOpenSubgroups hBasis hCover
    H (isClosed_orbitStabilizer P U (s.representative j) hP) τ hsmooth θ
  let eo := Submodule.quotEquivOfEqBot _
    (relations_top_eq_bot_of_subsingleton τ
      ((θ.toMonoidHom.comp H.subtype).comp (⊤ : Subgroup H).subtype))
  let e := smoothInducedSurvivingOrbitEquiv P U hP hU hBasis hCover hlim θ ρ hρ s j hvanish
  exact ⟨e.equiv.trans (ec.trans eo)⟩

end Generic

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The normalized inducing representation `u m ↦ δ^{1/2}(m) τ(m)` of the lifted Borel subgroup
attached to a smooth representation `τ` of the covered torus that is genuine for the fixed
coefficient character `ε`. -/
def kpBorelInducing (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε
    (BlockShape.singletons (r + 1))) :
    Representation ℂ (kpBorel σ) τ.obj.obj :=
  letI : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  (ClosedSemidirect.trivialRadicalCharacter (kpParabolicTriple σ D hn _)).covariance
    (kpParabolicTriple σ D hn _).halfModulus τ.obj.representation

/-- The genuine normalized induction of `τ` is the smooth induction of `kpBorelInducing τ`. -/
theorem kpNormalizedInduction_representation
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ((kpNormalizedInduction σ D hn ε (BlockShape.singletons (r + 1))).obj τ).obj.representation =
      Induction.smoothInduced (kpBorel σ) (kpBorelInducing σ D hn ε τ) :=
  rfl

/-- The lifted radical acts trivially through the inducing representation. -/
theorem kpBorelInducing_apply_of_mem
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1)))
    (p : kpBorel σ) (hp : (p : σ.Extension) ∈ kpWhittakerSubgroup σ D hn) (v : τ.obj.obj) :
    kpBorelInducing σ D hn ε τ p v = v := by
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact trivialRadicalCharacter_covariance_apply_of_mem
    (kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))) τ.obj.representation p hp v

/-- The inducing representation is smooth. -/
theorem isSmooth_kpBorelInducing
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsSmooth (kpBorelInducing σ D hn ε τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  exact isSmooth_trivialRadicalCharacter_covariance
    (kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))) τ.obj.representation
    (SmoothRep.isSmooth τ.obj)

/-- On a double coset other than the open cell, some element of the stabilizer acts trivially
through the inducing representation but is detected by the Whittaker character. -/
theorem kpNonOpenCell (ψ : UnitaryAdditiveCharacter F)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1)))
    (v : MinimalRepresentatives (BlockShape.singletons (r + 1)) (BlockShape.singletons (r + 1)))
    (hv : v.val ≠ (BlockShape.singletons (r + 1)).reversePermutation.symm) :
    ∃ x : orbitStabilizer (kpBorel σ) (kpWhittakerSubgroup σ D hn)
        (sectionMap σ (permutation (r + 1) F v.val)),
      (∀ w, kpBorelInducing σ D hn ε τ (stabilizerToInducing (kpBorel σ)
        (kpWhittakerSubgroup σ D hn) (sectionMap σ (permutation (r + 1) F v.val)) x) w = w) ∧
        kpWhittakerCharacter σ D hn ψ x.val ≠ 1 := by
  obtain ⟨x, hx, hxθ⟩ := kpNonOpenWitness σ D hn ψ v hv
  have hxP : x ∈ orbitStabilizer (kpBorel σ) (kpWhittakerSubgroup σ D hn)
      (sectionMap σ (permutation (r + 1) F v.val)) := by
    change (MulAut.conj (sectionMap σ (permutation (r + 1) F v.val))⁻¹) x.val ∈ kpBorel σ
    rw [MulAut.conj_apply, inv_inv]
    exact kpWhittakerSubgroup_le_kpBorel σ D hn hx
  refine ⟨⟨x, hxP⟩, fun w => kpBorelInducing_apply_of_mem σ D hn ε τ _ ?_ w, hxθ⟩
  rw [stabilizerToInducing_apply]
  exact hx

/-- Given an ordering of the double cosets by lifted minimal permutation matrices, the Whittaker
coinvariants of the principal series induced from a smooth representation `τ` of the covered
torus that is genuine for the fixed coefficient character `ε` are linearly isomorphic to the
space of `τ`. -/
theorem kpWhittakerCoinvariants_of_ordering (ψ : UnitaryAdditiveCharacter F)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1))) {m : ℕ}
    (s : letI : TopologicalSpace σ.Extension := D.topology
      OrderedDoubleCosets (kpBorel σ) (kpWhittakerSubgroup σ D hn) m)
    (e : Fin m ≃ MinimalRepresentatives (BlockShape.singletons (r + 1))
      (BlockShape.singletons (r + 1)))
    (he : letI : TopologicalSpace σ.Extension := D.topology
      ∀ i, s.representative i = sectionMap σ (permutation (r + 1) F (e i).val)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    Nonempty (Coinvariants (Induction.smoothInduced (kpBorel σ) (kpBorelInducing σ D hn ε τ))
      (kpWhittakerSubgroup σ D hn) (kpWhittakerCharacter σ D hn ψ) ≃ₗ[ℂ] τ.obj.obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  let : CompactSpace (Induction.LeftQuotient (kpBorel σ)) := kpCompactSpace_leftQuotient σ D hn
  let B := BlockShape.singletons (r + 1)
  let T := kpParabolicTriple σ D hn B
  let θ : Induction.SmoothCharacter ℂ (kpWhittakerSubgroup σ D hn) :=
    ⟨kpWhittakerCharacter σ D hn ψ, isOpen_ker_kpWhittakerCharacter σ D hn ψ⟩
  let vopen : MinimalRepresentatives B B :=
    ⟨B.reversePermutation.symm, Whittaker.reversePermutation_isMinimalRepresentative B⟩
  let j := e.symm vopen
  have hrep : s.representative j =
      sectionMap σ (permutation (r + 1) F B.reversePermutation.symm) := by
    rw [he j]
    change sectionMap σ (permutation (r + 1) F (e (e.symm vopen)).val) = _
    rw [e.apply_symm_apply]
  refine coinvariants_smoothInduced_of_openCell (kpBorel σ) (kpWhittakerSubgroup σ D hn)
    T.closed_P T.closed_U (kpWhittakerSubgroup_compactOpenBasis σ D hn)
    (kpWhittakerSubgroup_compactOpenCover σ D hn)
    (kpWhittakerSubgroup_isLimitOfCompactSubgroups σ D hn) θ (kpBorelInducing σ D hn ε τ)
    (isSmooth_kpBorelInducing σ D hn ε τ) s j ?_ ?_
  · intro i hi
    rw [he i]
    refine kpNonOpenCell σ D hn ε ψ τ (e i) ?_
    intro hv
    apply hi
    apply e.injective
    change e i = e (e.symm vopen)
    rw [e.apply_symm_apply]
    exact Subtype.ext hv
  · rw [hrep]
    exact ⟨fun a b => (kpOpenStabilizer_eq_one σ D hn a).trans
      (kpOpenStabilizer_eq_one σ D hn b).symm⟩

/-- For a smooth representation `τ` of the covered torus that is genuine for the fixed
coefficient character `ε`, the Whittaker coinvariants of its principal series are linearly
isomorphic to the space of `τ`. -/
theorem kpWhittakerCoinvariants (ψ : UnitaryAdditiveCharacter F)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    Nonempty (Coinvariants (Induction.smoothInduced (kpBorel σ) (kpBorelInducing σ D hn ε τ))
      (kpWhittakerSubgroup σ D hn) (kpWhittakerCharacter σ D hn ψ) ≃ₗ[ℂ] τ.obj.obj) :=
  (kpOrbitOrdering σ D hn).elim fun _ h => h.elim fun s h => h.elim fun e he =>
    kpWhittakerCoinvariants_of_ordering σ D hn ε ψ τ s e he

end Cover

/-- The Library's generalization of Kazhdan–Patterson, Lemma I.3.2, to the locally split
cocycle covers in `KPWhittakerDimensionStatement`. A maximal commutative subgroup `Ω` of the
covered torus has finite index. For a continuous character `ω` of `Ω` agreeing with `ε` on the
coefficients, the Whittaker functionals on the genuine principal series induced from `ω` have
dimension `[H̃ : Ω]`. -/
theorem kpWhittakerDimension : KPWhittakerDimensionStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε ψ Ω hΩ ω
  let : TopologicalSpace σ.Extension := D.topology
  intro hΩι hωc hω
  refine ⟨finiteIndex_of_isMaximalCommutative σ hn Ω hΩ, ?_⟩
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let τ := genuineTorusInduction σ D ε Ω hΩι ω hω
  obtain ⟨eV⟩ := kpWhittakerCoinvariants σ D hn ε ψ τ
  have hrank : Module.rank ℂ τ.obj.obj = Ω.index :=
    rank_smoothFunctions_of_isMaximalCommutative σ D hn Ω hΩ ω hωc
  have : Module.Finite ℂ τ.obj.obj := Module.finite_of_rank_eq_nat hrank
  change Module.rank ℂ (Whittaker.functionals (kpWhittakerSubgroup σ D hn)
    (kpWhittakerCharacter σ D hn ψ)
    (Induction.smoothInduced (kpBorel σ) (kpBorelInducing σ D hn ε τ))) = _
  rw [(Whittaker.functionalsLocalizationDualEquiv _ _ _).rank_eq,
    eV.dualMap.symm.rank_eq, Module.dual_rank_eq, Cardinal.lift_uzero, hrank]

end Langlands.KazhdanPatterson
