import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelJacquetStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelAdjunctionStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesQuotientJacquetProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.HeisenbergSmoothInduction
import Langlands.Representation.Filtration.CentralCharacterSplitting
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Jacquet.LocalizedSubrepresentations

/-!
# A Borel Jacquet criterion for subrepresentations of genuine principal series

Let `V(R)` be a genuine principal series of a Kazhdan–Patterson cover of `GL_r` whose central
character is regular. This file proves a criterion for an inclusion `B ≤ A` of
subrepresentations of `V(R)` with `A ≤ B` (`le_of_kpBorelJacquetCriterion`): it suffices that
for every Weyl element `w` there is an intertwiner `f : V(R) → V(R')` to a principal series
whose central character is the `w`-twist of that of `R`, which is either nonzero on `A`, or
nonzero and zero on `B`.

The proof uses the normalized Jacquet module `J` for the covered Borel subgroup.

* Kazhdan–Patterson, Proposition I.2.1 (`KPPrincipalBorelJacquetStatement`), taken as a
  hypothesis, gives a filtration of `J(V(R))` with the Weyl-twisted torus representations as
  graded pieces. At regular central character, the splitting lemma
  `CentralCharacterSplitting.splitting_of_distinct_centralCharacters` turns it into the
  decomposition of every subrepresentation of `J(V(R))` along the irreducible central-character
  spaces (`kpBorelJacquet_splitting`).
* Kazhdan–Patterson, Lemma I.2.7 (`KPPrincipalBorelAdjunctionStatement`), taken as a
  hypothesis, shows that an intertwiner `f : V(R) → V(R')` which is nonzero on `X` puts the
  central-character space of `R'` inside `J(X)` and outside `J(ker f)`
  (`kpBorelJacquet_le_and_ker_inf_eq_bot`).
* Bernstein–Zelevinsky's detection of nonzero representations by Jacquet modules, in the form
  `kpUniformJacquet_detects_nontrivial`, shows that a genuine subquotient of a principal series
  with zero Borel Jacquet module vanishes (`subsingleton_of_torusInduction_subquotient`), so
  an inclusion of Jacquet modules of subrepresentations lifts to the subrepresentations
  (`le_of_localizedSubrep_le`).
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

private theorem isIrreducible_of_equiv' {M V W : Type*} [Group M]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ M V} {π : Representation ℂ M W}
    (e : ρ.Equiv π) (hπ : π.IsIrreducible) : ρ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hπ ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap)
    e.bijective).mpr hπ

private theorem exists_ne_zero_of_isIrreducible {M V : Type*} [Group M]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V} (hρ : ρ.IsIrreducible) :
    ∃ v : V, v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  ext v
  simp [hcon v]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A genuine subquotient of a representation normalized-induced from the covered torus
vanishes when its normalized Jacquet module for the covered Borel subgroup vanishes. The block
shape `B` is any shape equal to the root shape of the empty root set. -/
theorem subsingleton_of_torusInduction_subquotient {B : BlockShape r}
    (hB : kpRootShape r ∅ = B)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hY : letI : TopologicalSpace σ.Extension := D.topology
      Y.obj.IsSubquotient ((kpNormalizedInduction.{u, u} σ D hn ε B).obj τ).obj)
    (hJ : Subsingleton ((kpNormalizedJacquet.{u, u} σ D hn ε B).obj Y).obj) :
    Subsingleton Y.obj := by
  subst hB
  let : TopologicalSpace σ.Extension := D.topology
  by_contra hne
  have hYn : Nontrivial Y.obj := not_subsingleton_iff_nontrivial.mp hne
  let e := kpStandardLeviUnivEquiv σ D
  let X := SmoothRep.pullback e Y.obj
  let A := τ.obj
  have hA : IsKPStandardCuspidal σ D hn ∅ A := fun J hJ =>
    absurd hJ (Finset.not_ssubset_empty J)
  have hsize : ∀ i, (kpRootShape r ∅).size i = 1 := by
    rw [kpRootShape_empty]
    intro i
    rfl
  have hq : SmoothRep.IsSubquotient X
      (SmoothRep.pullback e
        ((kpNormalizedInduction.{u, u} σ D hn ε (kpRootShape r ∅)).obj τ).obj) :=
    hY.pullback e
  have hX : SmoothRep.IsSubquotient X
      ((kpLeviJacquet σ D hn (Finset.subset_univ Finset.univ)).obj
        ((kpLeviInduction σ D hn (Finset.subset_univ ∅)).obj A)) :=
    (hq.of_iso_right (kpAmbientInductionIso σ D hn ε ∅ τ)).of_iso_right
      (kpLeviJacquet_identityIso σ D hn Finset.univ _).symm
  have hXne : Nontrivial X := hYn
  obtain ⟨_, hXJ⟩ := kpUniformJacquet_detects_nontrivial σ D hn (d := 1)
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages ∅ Finset.univ Finset.univ
    (Finset.subset_univ ∅) (Finset.subset_univ Finset.univ) Nat.one_pos hsize A hA X hX hXne
  have hsub : Subsingleton ((kpLeviJacquet σ D hn (Finset.subset_univ ∅)).obj X) :=
    (SmoothRep.equivOfIso
      (kpAmbientJacquetIso σ D hn ε ∅ Y)).toLinearEquiv.symm.injective.subsingleton
  exact not_nontrivial_iff_subsingleton.mpr hsub hXJ

/-- If `Y ≤ Y'` are subrepresentations of a genuine principal series and the normalized Borel
Jacquet module of `Y'` lies in that of `Y`, then `Y' ≤ Y`: the subquotient `Y' / Y` is genuine
and has zero Jacquet module. -/
theorem le_of_localizedSubrep_le (R : KPPrincipalSeriesCharacter σ D ε)
    {Y Y' : Subrepresentation (letI := D.topology; (R.principalSeries hn).obj.representation)}
    (hYY' : Y ≤ Y')
    (h : letI := D.topology
      letI : LocallyCompactSpace (GeneralLinear r F) :=
        LocalFieldTopology.generalLinear_locallyCompactSpace F r
      letI : NonarchimedeanGroup (GeneralLinear r F) :=
        LocalFieldTopology.generalLinear_nonarchimedean F r
      letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
      letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
      (trivialRadicalCharacter (kpParabolicTriple σ D hn (BlockShape.singletons r))).localizedSubrep
          (R.principalSeries hn).obj Y' ≤
        (trivialRadicalCharacter (kpParabolicTriple σ D hn (BlockShape.singletons r))).localizedSubrep
          (R.principalSeries hn).obj Y) :
    Y' ≤ Y := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  let χ := trivialRadicalCharacter T
  let V := (R.principalSeries hn).obj
  let Z := SmoothRep.subquotient V Y' (ClosedSemidirect.Character.subrepOf V Y Y')
  have hJZ : Subsingleton (χ.normalizedLocalizationFunctor.obj Z) :=
    χ.subsingleton_localization_subquotient (kpBorelRadical_isLimitOfCompactSubgroups σ D hn)
      V hYY' h
  have hZV : Z.IsSubquotient V := ⟨Y', _, ⟨Iso.refl _⟩⟩
  let Zg : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
    ⟨Z, GenuineSmoothRep.property_of_subquotient _ ε hZV (R.principalSeries hn).property⟩
  have hZ : Subsingleton Z :=
    subsingleton_of_torusInduction_subquotient σ D hn ε (kpRootShape_empty r)
      R.torusRepresentation Zg hZV hJZ
  intro v hv
  have h0 := @Subsingleton.elim _ hZ
    (SmoothRep.hom (SmoothRep.mkQ (SmoothRep.subrepresentation V Y')
      (ClosedSemidirect.Character.subrepOf V Y Y')) ⟨v, hv⟩) 0
  have hmem := (Submodule.Quotient.mk_eq_zero _).mp h0
  exact hmem

/-- Kazhdan–Patterson, Proposition I.2.1, at regular central character: every
subrepresentation of the normalized Borel Jacquet module of a genuine principal series is the
sum of its intersections with the central-character spaces of the Weyl twists of the central
character, and each of these spaces is irreducible. -/
theorem kpBorelJacquet_splitting (hBJ : KPPrincipalBorelJacquetStatement.{u})
    (R : KPPrincipalSeriesCharacter σ D ε) (hreg : IsKPRegular σ R.centralCharacter)
    (g : Equiv.Perm (Fin r) → σ.Extension) (hg : ∀ w, projection σ (g w) = permutation r F w) :
    letI := D.topology
    let J := ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj
      (R.principalSeries hn)).obj
    (∀ S : Subrepresentation J.representation,
      S = ⨆ w, S ⊓ centralCharacterSpace J.representation
        (kpWeylTwist σ (hg w) R.centralCharacter) 1) ∧
      ∀ w, (centralCharacterSpace J.representation
        (kpWeylTwist σ (hg w) R.centralCharacter) 1).toRepresentation.IsIrreducible := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M :=
    subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  intro J
  let ω (w : Equiv.Perm (Fin r)) := kpWeylTwist σ (hg w) R.centralCharacter
  have hω : Function.Injective ω := fun w w' h =>
    eq_of_kpWeylTwist_eq_kpWeylTwist σ hreg (hg w) (hg w') h
  obtain ⟨⟨m, e, C, _, hgrIso⟩, _⟩ := hBJ F r n σ D hn ε R g hg
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag (Q : KPPrincipalSeriesCharacter σ D ε) :=
    isLagrangian_of_isMaximalCommutative σ Q.maximal
  have hInj (Q : KPPrincipalSeriesCharacter σ D ε) :=
    injective_comp_inclusion_range_leviCoefficientInclusion σ ε
      (fun a => Q.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
      Q.character Q.coefficient (hN.le_of_isLagrangian (hLag Q))
  have hIrred (Q : KPPrincipalSeriesCharacter σ D ε) :
      Q.torusRepresentation.obj.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN (hLag Q) Q.character (hInj Q) Q.continuous_character
  have hAct (Q : KPPrincipalSeriesCharacter σ D ε) (z : Subgroup.center M)
      (v : Q.torusRepresentation.obj) :
      Q.torusRepresentation.obj.representation z v = (Q.centralCharacter z : ℂ) • v :=
    smoothInduced_lagrangian_apply_of_mem_center (hLag Q) Q.character z.property v
  have hgr (i : Fin m) (z : Subgroup.center M) (v : C.gradedRepresentation i) :
      (C.gradedRepresentation i).ρ (z : M) v = (ω (e i) z : ℂ) • v := by
    have hi := hgrIso i
    obtain ⟨φ⟩ := hi
    have hφ := hAct (R.weylTwist (hg (e i))) z
    have φ' := Representation.equivOfIso φ
    exact apply_eq_smul_of_equiv φ' hφ v
  have hsplit := CentralCharacterSplitting.splitting_of_distinct_centralCharacters C
    (fun i => ω (e i)) (hω.comp e.injective) hgr
  obtain ⟨h₁, _, h₃⟩ := hsplit
  refine ⟨fun S => ?_, fun w => ?_⟩
  · have h : S = ⨆ i, S ⊓ centralCharacterSpace J.representation (ω (e i)) 1 := h₃ S
    exact h.trans (e.iSup_comp (g := fun w => S ⊓ centralCharacterSpace J.representation (ω w) 1))
  · obtain ⟨i, rfl⟩ := e.surjective w
    obtain ⟨f₁⟩ := h₁ i
    obtain ⟨φ⟩ := hgrIso i
    have φ' := Representation.equivOfIso φ
    have hf := f₁.trans φ'
    exact isIrreducible_of_equiv' hf (hIrred (R.weylTwist (hg (e i))))

set_option maxHeartbeats 1000000 in
/-- Kazhdan–Patterson, Lemma I.2.7, applied to the image of a subrepresentation: if an
intertwiner `f : V(R) → V(R')` is nonzero on a subrepresentation `X` and the central character
of `R'` is the `w`-twist of that of `R`, then the corresponding (irreducible) central-character
space of the normalized Borel Jacquet module of `V(R)` lies in the Jacquet module of `X` and
meets the kernel of the Jacquet module of `f` trivially. -/
theorem kpBorelJacquet_le_and_ker_inf_eq_bot (hBJ : KPPrincipalBorelJacquetStatement.{u})
    (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    (R R' : KPPrincipalSeriesCharacter σ D ε) (hreg : IsKPRegular σ R.centralCharacter)
    (g : Equiv.Perm (Fin r) → σ.Extension) (hg : ∀ w, projection σ (g w) = permutation r F w)
    (w : Equiv.Perm (Fin r)) (hR' : R'.centralCharacter = kpWeylTwist σ (hg w) R.centralCharacter)
    (f : KPPrincipalSeriesIntertwiner hn R R')
    (X : Subrepresentation (letI := D.topology; (R.principalSeries hn).obj.representation))
    {v : letI := D.topology; (R.principalSeries hn).obj} (hv : v ∈ X) (hfv : f v ≠ 0) :
    letI := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    let χ := trivialRadicalCharacter (kpParabolicTriple σ D hn (BlockShape.singletons r))
    let V := (R.principalSeries hn).obj
    let C := centralCharacterSpace (χ.normalizedLocalizationFunctor.obj V).representation
      (kpWeylTwist σ (hg w) R.centralCharacter) 1
    C ≤ χ.localizedSubrep V X ∧
      (SmoothRep.hom (χ.normalizedLocalizationFunctor.map
        (SmoothRep.ofHom (A := V) (B := (R'.principalSeries hn).obj) f))).ker ⊓ C = ⊥ := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M :=
    subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  intro χ V C
  let V' := (R'.principalSeries hn).obj
  let ω (w : Equiv.Perm (Fin r)) := kpWeylTwist σ (hg w) R.centralCharacter
  have hω : Function.Injective ω := fun w w' h =>
    eq_of_kpWeylTwist_eq_kpWeylTwist σ hreg (hg w) (hg w') h
  obtain ⟨hS, hC⟩ := kpBorelJacquet_splitting σ D hn ε hBJ R hreg g hg
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag := isLagrangian_of_isMaximalCommutative σ R'.maximal
  have hInj := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
      (fun a => R'.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
      R'.character R'.coefficient (hN.le_of_isLagrangian hLag)
  have hIrred : R'.torusRepresentation.obj.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN hLag R'.character hInj R'.continuous_character
  have hAct (z : Subgroup.center M) (t : R'.torusRepresentation.obj) :
      R'.torusRepresentation.obj.representation z t = (R'.centralCharacter z : ℂ) • t :=
    smoothInduced_lagrangian_apply_of_mem_center hLag R'.character z.property t
  have hτadm : R'.torusRepresentation.obj.IsAdmissible := by
    have : FiniteDimensional ℂ R'.torusRepresentation.obj :=
      finiteDimensional_smoothInduced_lagrangian hN hLag R'.character
    exact JacquetLanglands.isAdmissible_of_finiteDimensional R'.torusRepresentation.obj.isSmooth
  have hV'adm : V'.IsAdmissible :=
    isAdmissible_kpNormalizedInduction σ D hn (BlockShape.singletons r) ε
      R'.torusRepresentation hτadm
  let f' : V ⟶ V' := SmoothRep.ofHom f
  let W := Subrepresentation.mapIntertwining (SmoothRep.hom f') X
  let W' := SmoothRep.subrepresentation V' W
  have hW'adm : W'.IsAdmissible :=
    isAdmissible_of_injective (SmoothRep.hom (SmoothRep.subtype V' W))
      (SmoothRep.subtype_injective V' W) hV'adm
  have hne : SmoothRep.subtype V' W ≠ 0 := by
    intro h0
    apply hfv
    let x : W.toSubmodule := ⟨f v, v, hv, rfl⟩
    have h1 : SmoothRep.hom (SmoothRep.subtype V' W) x = SmoothRep.hom (0 : W' ⟶ V') x := by
      rw [h0]
    exact h1
  obtain ⟨φ, hφ⟩ := (hAdj F r n σ D hn ε R' W' hW'adm).mpr ⟨SmoothRep.subtype V' W, hne⟩
  obtain ⟨t, ht⟩ := exists_ne_zero_of_isIrreducible hIrred
  let ι := χ.normalizedLocalizationFunctor.map (SmoothRep.subtype V' W)
  let y := SmoothRep.hom ι (SmoothRep.hom φ t)
  have hy0 : y ≠ 0 := by
    have hι := χ.normalizedLocalizationFunctor_map_injective
      (kpBorelRadical_isLimitOfCompactSubgroups σ D hn) (SmoothRep.subtype V' W)
      (SmoothRep.subtype_injective V' W)
    intro h0
    have h2 : SmoothRep.hom φ t = 0 := hι (h0.trans (map_zero _).symm)
    exact ht (hφ (h2.trans (map_zero _).symm))
  have hyC : y ∈ centralCharacterSpace (χ.normalizedLocalizationFunctor.obj V').representation
      (ω w) 1 := by
    refine (mem_centralCharacterSpace_one
      (χ.normalizedLocalizationFunctor.obj V').representation (ω w) y).mpr fun (z : Subgroup.center M) => ?_
    have hc : ((R'.centralCharacter z : ℂˣ) : ℂ) = ((ω w z : ℂˣ) : ℂ) :=
      congrArg (fun χ' : Subgroup.center M →* ℂˣ => ((χ' z : ℂˣ) : ℂ)) hR'
    have hz : R'.torusRepresentation.obj.representation (z : M) t = ((ω w z : ℂˣ) : ℂ) • t :=
      (hAct z t).trans (congrArg (· • t) hc)
    have e1 := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom φ) (z : M) t
    have e2 := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom ι) (z : M)
      (SmoothRep.hom φ t)
    show (χ.normalizedLocalizationFunctor.obj V').representation (z : M)
        (SmoothRep.hom ι (SmoothRep.hom φ t)) =
      ((ω w z : ℂˣ) : ℂ) • SmoothRep.hom ι (SmoothRep.hom φ t)
    exact e2.symm.trans ((congrArg (SmoothRep.hom ι) (e1.symm.trans
      ((congrArg (SmoothRep.hom φ) hz).trans (map_smul _ _ _)))).trans (map_smul _ _ _))
  have hyL : y ∈ χ.localizedSubrep V' W := ⟨SmoothRep.hom φ t, rfl⟩
  rw [χ.localizedSubrep_mapIntertwining f' X] at hyL
  obtain ⟨a, ha, hay⟩ := hyL
  have hS' := hS (χ.localizedSubrep V X)
  have hC' := hC w
  exact le_and_ker_inf_eq_bot_of_map ω hω (χ.localizedSubrep V X) hS' w hC'
    (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f')) ha (hay ▸ hyC) (hay ▸ hy0)

/-- **Borel Jacquet criterion.** Let `A ≤ B` be subrepresentations of a genuine principal series
`V(R)` with regular central character. Suppose that for every Weyl element `w` there is an
intertwiner `f : V(R) → V(R')` to a principal series whose central character is the `w`-twist of
that of `R`, which is nonzero on `A`, or which is nonzero and vanishes on `B`. Then `B ≤ A`. -/
theorem le_of_kpBorelJacquetCriterion (hBJ : KPPrincipalBorelJacquetStatement.{u})
    (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    (R : KPPrincipalSeriesCharacter σ D ε) (hreg : IsKPRegular σ R.centralCharacter)
    {A B : Subrepresentation (letI := D.topology; (R.principalSeries hn).obj.representation)}
    (hAB : A ≤ B)
    (h : ∀ w : Equiv.Perm (Fin r), ∃ (g : σ.Extension) (hg : projection σ g = permutation r F w)
      (R' : KPPrincipalSeriesCharacter σ D ε) (f : KPPrincipalSeriesIntertwiner hn R R'),
      R'.centralCharacter = kpWeylTwist σ hg R.centralCharacter ∧
        ((∃ v ∈ A, f v ≠ 0) ∨ ((∃ v, f v ≠ 0) ∧ ∀ v ∈ B, f v = 0))) :
    B ≤ A := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let χ := trivialRadicalCharacter (kpParabolicTriple σ D hn (BlockShape.singletons r))
  let V := (R.principalSeries hn).obj
  choose g₀ hg₀ using fun w => projection_surjective σ (permutation r F w)
  apply le_of_localizedSubrep_le σ D hn ε R hAB
  obtain ⟨hS, _⟩ := kpBorelJacquet_splitting σ D hn ε hBJ R hreg g₀ hg₀
  have hSB := hS (χ.localizedSubrep V B)
  refine hSB.le.trans (iSup_le fun w => ?_)
  obtain ⟨g, hg, R', f, hR', hf⟩ := h w
  have hR'' : R'.centralCharacter = kpWeylTwist σ (hg₀ w) R.centralCharacter :=
    hR'.trans (kpWeylTwist_eq σ hg (hg₀ w) R.centralCharacter)
  rcases hf with ⟨v, hv, hfv⟩ | ⟨⟨v, hfv⟩, hB⟩
  · have key := (kpBorelJacquet_le_and_ker_inf_eq_bot σ D hn ε hBJ hAdj R R' hreg g₀ hg₀ w hR''
      f A hv hfv).1
    exact inf_le_right.trans key
  · have key := (kpBorelJacquet_le_and_ker_inf_eq_bot σ D hn ε hBJ hAdj R R' hreg g₀ hg₀ w hR''
      f ⊤ (v := v) trivial hfv).2
    let f' : V ⟶ (R'.principalSeries hn).obj := SmoothRep.ofHom f
    have hBk : B ≤ (SmoothRep.hom f').ker := fun x hx => hB x hx
    have hJB := (χ.localizedSubrep_mono V hBk).trans (χ.localizedSubrep_ker_le f')
    calc _ ≤ (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f')).ker ⊓
          centralCharacterSpace (χ.normalizedLocalizationFunctor.obj V).representation
            (kpWeylTwist σ (hg₀ w) R.centralCharacter) 1 := inf_le_inf_right _ hJB
      _ = ⊥ := key
      _ ≤ _ := bot_le

end Langlands.KazhdanPatterson
