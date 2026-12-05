import Langlands.BaseChange.TwistedCharacter.Devissage

/-!
# Reduction of character-twisted distributions to irreducibles

Let `χ : G → ℂ` take nonzero values. An endomorphism `T` of a representation `ρ` is
*`χ`-twisted* when `ρ g ∘ T = χ g · (T ∘ ρ g)` for every `g`; for `G = GL_n(F)` and
`χ = κ ∘ det` the nonzero `χ`-twisted endomorphisms are exactly the `κ`-intertwiners of
`IsKappaIntertwiner`, while the dévissage below also admits the zero endomorphism. This module
proves that the
twisted distribution `φ ↦ tr(ρ(φ) ∘ T)` of an admissible finite-length representation with a
`χ`-twisted endomorphism lies in every subspace of distributions containing the twisted
distributions of its irreducible subquotients for all their `χ`-twisted endomorphisms. It is
the analogue for character twists of `twistedDistribution_mem_of_finiteLength`. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis CategoryTheory

universe uG z

variable {G : Type uG} [Group G]
  {V : Type z} [AddCommGroup V] [Module ℂ V]

section Socle

open Classification

variable {ρ : Representation ℂ G V}

/-- The image of an invariant subspace under a `χ`-twisted endomorphism, as an invariant
subspace: `ρ g (T v) = χ g • T (ρ g v)`. -/
def characterTwistedImage (χ : G → ℂ) (T : Module.End ℂ V)
    (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g)) (S : Subrepresentation ρ) :
    Subrepresentation ρ where
  toSubmodule := S.toSubmodule.map T
  apply_mem_toSubmodule g v hv := by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    have h := LinearMap.congr_fun (hT g) w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (S.apply_mem_toSubmodule g hw))

/-- The preimage of an invariant subspace under a `χ`-twisted endomorphism, for `χ` with
nonzero values, is invariant. -/
def characterTwistedPreimage (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0) (T : Module.End ℂ V)
    (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g)) (S : Subrepresentation ρ) :
    Subrepresentation ρ where
  toSubmodule := S.toSubmodule.comap T
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_comap] at hv ⊢
    have h := LinearMap.congr_fun (hT g) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    have h' : T (ρ g v) = (χ g)⁻¹ • ρ g (T v) := by
      rw [h, smul_smul, inv_mul_cancel₀ (hχ g), one_smul]
    rw [h']
    exact Submodule.smul_mem _ _ (S.apply_mem_toSubmodule g hv)

/-- A `χ`-twisted endomorphism maps an irreducible invariant subspace to `0` or to an
irreducible invariant subspace. -/
theorem characterTwistedImage_eq_bot_or_isAtom (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0)
    (T : Module.End ℂ V) (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g)) {S : Subrepresentation ρ}
    (hS : IsAtom S) :
    characterTwistedImage χ T hT S = ⊥ ∨ IsAtom (characterTwistedImage χ T hT S) := by
  by_cases h0 : characterTwistedImage χ T hT S = ⊥
  · exact Or.inl h0
  refine Or.inr ⟨h0, fun R hR => ?_⟩
  let C : Subrepresentation ρ := characterTwistedPreimage χ hχ T hT R ⊓ S
  have hCS : C ≤ S := inf_le_right
  rcases (hS.le_iff.mp hCS) with hC | hC
  · apply Subrepresentation.toSubmodule_injective
    refine (Submodule.eq_bot_iff _).mpr fun r hr => ?_
    have hr' : r ∈ (characterTwistedImage χ T hT S).toSubmodule := hR.le hr
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hr'
    have hsC : s ∈ C.toSubmodule := ⟨hr, hs⟩
    rw [hC] at hsC
    have hs0 : s = 0 := (Submodule.mem_bot ℂ).mp hsC
    rw [hs0, map_zero]
  · exfalso
    apply hR.not_ge
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hr
    have hsC : s ∈ C.toSubmodule := by rw [hC]; exact hs
    exact hsC.1

/-- A `χ`-twisted endomorphism maps the canonical socle into itself. -/
theorem map_socle_le_of_character_twisted (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0)
    (T : Module.End ℂ V) (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g)) :
    (socle ρ).toSubmodule.map T ≤ (socle ρ).toSubmodule := by
  rw [socle_eq_iSup_atoms, Langlands.Subrepresentation.toSubmodule_iSup, Submodule.map_iSup]
  refine iSup_le fun S => ?_
  rcases characterTwistedImage_eq_bot_or_isAtom χ hχ T hT S.property with h | h
  · have h' : (S.val.toSubmodule.map T) = ⊥ := congrArg Subrepresentation.toSubmodule h
    rw [h']
    exact bot_le
  · exact le_iSup (fun S : {S : Subrepresentation ρ // IsAtom S} => S.val.toSubmodule)
      ⟨characterTwistedImage χ T hT S.val, h⟩

end Socle

section Semisimple

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (χ : G → ℂ) (L : Submodule ℂ (Distribution G))

/-- The twisted trace of a `χ`-twisted endomorphism of a Noetherian semisimple admissible
representation lies in every subspace containing the twisted traces of all `χ`-twisted
endomorphisms of its irreducible subrepresentations. -/
theorem twistedDistribution_mem_of_semisimple_character (B : SmoothRep.{0,uG,z} ℂ G)
    (hB : B.IsAdmissible) [IsNoetherian (MonoidAlgebra ℂ G) B.representation.asModule]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) B.representation.asModule]
    (T : Module.End ℂ B) (hT : ∀ g, B.representation g ∘ₗ T = χ g • (T ∘ₗ B.representation g))
    (hspan : ∀ (D : SmoothRep.{0,uG,z} ℂ G) (hD : D.IsAdmissible),
      D.IsIrreducible → SmoothRep.IsSubrepresentation D B →
      ∀ A : Module.End ℂ D, (∀ g, D.representation g ∘ₗ A = χ g • (A ∘ₗ D.representation g)) →
        twistedDistribution μ D.representation hD A ∈ L) :
    twistedDistribution μ B.representation hB T ∈ L := by
  classical
  obtain ⟨s, hind, htop, hs⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top
    (MonoidAlgebra ℂ G) B.representation.asModule
  have hfin : s.Finite := WellFoundedGT.finite_of_sSupIndep hind
  have := hfin.to_subtype
  let e₀ := Finite.equivFin s
  let O := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := B.representation)
  let n := Nat.card s
  let S : Fin n → Subrepresentation B.representation := fun i => O.symm (e₀.symm i).val
  have hS : ∀ i, IsAtom (S i) := fun i =>
    (O.symm.isAtom_iff _).mpr (isSimpleModule_iff_isAtom.mp (hs _ (e₀.symm i).property))
  have hin : iSupIndep S :=
    (((sSupIndep_iff s).mp hind).comp e₀.symm.injective).map_orderIso O.symm
  have htop' : ⨆ i, S i = ⊤ := by
    change ⨆ i, O.symm (e₀.symm i).val = ⊤
    rw [← O.symm.map_iSup (fun i => (e₀.symm i).val), e₀.symm.iSup_comp (g := fun m : s => m.val),
      ← sSup_eq_iSup', htop, O.symm.map_top]
  let W (i : Fin n) : Type z := (S i).toSubmodule
  let π (i : Fin n) : Representation ℂ G (W i) := (S i).toRepresentation
  let M := Representation.directSum π
  have hint : DirectSum.IsInternal (fun i => (S i).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (FiniteCharacter.iSupIndep_toSubmodule hin) (by
        rw [← Langlands.Subrepresentation.toSubmodule_iSup, htop']
        rfl)
  let e : M.Equiv B.representation := Representation.Equiv.mk
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hint) fun g => by
      refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun x => ?_
      change DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
          (DirectSum.lmap (fun i => π i g) (DirectSum.lof ℂ (Fin n) W i x)) =
        B.representation g (DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
          (DirectSum.lof ℂ (Fin n) W i x))
      rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof, DirectSum.coeLinearMap_lof]
      rfl
  let j (i : Fin n) : (π i).IntertwiningMap B.representation :=
    ⟨(S i).toSubmodule.subtype, fun _ => rfl⟩
  let p (i : Fin n) : M.IntertwiningMap (π i) :=
    ⟨DirectSum.component ℂ (Fin n) W i, fun _ => rfl⟩
  let q (i : Fin n) : B.representation.IntertwiningMap (π i) :=
    (p i).comp e.symm.toIntertwiningMap
  have hsum : ∑ i, (j i).toLinearMap ∘ₗ (q i).toLinearMap = LinearMap.id := by
    ext v
    rw [LinearMap.sum_apply]
    let x := e.symm v
    have hx : (∑ i, DirectSum.lof ℂ (Fin n) W i (x i)) = x := by
      ext i
      simp [DirectSum.lof_eq_of, DirectSum.of_apply]
    have he := congrArg e hx
    rw [map_sum] at he
    change (∑ i, (j i).toLinearMap ((q i).toLinearMap v)) = v
    calc
      (∑ i, (j i).toLinearMap ((q i).toLinearMap v)) =
          ∑ i, e (DirectSum.lof ℂ (Fin n) W i (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (x i : B) = DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
          (DirectSum.lof ℂ (Fin n) W i (x i))
        rw [DirectSum.coeLinearMap_lof]
      _ = v := he.trans (e.apply_symm_apply v)
  have hπ (i : Fin n) : IsAdmissible (π i) :=
    isAdmissible_of_injective (j i) Subtype.val_injective hB
  rw [twistedDistribution_eq_sum_diagonal μ _ hB π hπ j q hsum]
  apply L.sum_mem
  intro i _
  have hirr : (π i).IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hS i)
  refine hspan (SmoothRep.of (π i) (hπ i).1) (hπ i) hirr
    ⟨SmoothRep.ofHom (j i), Subtype.val_injective⟩ _ fun g => ?_
  apply LinearMap.ext
  intro w
  change π i g (q i (T (j i w))) = χ g • q i (T (j i (π i g w)))
  rw [(j i).isIntertwining, ← (q i).isIntertwining, ← map_smul]
  congr 1
  have h := LinearMap.congr_fun (hT g) (j i w)
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using h

end Semisimple

section Quotients

variable [TopologicalSpace G] {B : SmoothRep.{0,uG,z} ℂ G}
  (S : Subrepresentation B.representation) (T : Module.End ℂ B)
  (hS : ∀ v ∈ S.toSubmodule, T v ∈ S.toSubmodule)

/-- The restriction of an endomorphism to an invariant subspace it preserves, as an
endomorphism of the smooth subrepresentation. -/
def subrepresentationRestrictEnd : Module.End ℂ (B.subrepresentation S) :=
  T.restrict hS

/-- The endomorphism induced on the quotient by an invariant subspace it preserves. -/
def quotientDescendEnd : Module.End ℂ (B.quotient S) :=
  S.toSubmodule.mapQ S.toSubmodule T hS

variable {S T hS}

theorem subrepresentationRestrictEnd_twisted (χ : G → ℂ)
    (hT : ∀ g, B.representation g ∘ₗ T = χ g • (T ∘ₗ B.representation g)) (g : G) :
    (B.subrepresentation S).representation g ∘ₗ subrepresentationRestrictEnd S T hS =
      χ g • (subrepresentationRestrictEnd S T hS ∘ₗ (B.subrepresentation S).representation g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (hT g) x.val

theorem quotientDescendEnd_twisted (χ : G → ℂ)
    (hT : ∀ g, B.representation g ∘ₗ T = χ g • (T ∘ₗ B.representation g)) (g : G) :
    (B.quotient S).representation g ∘ₗ quotientDescendEnd S T hS =
      χ g • (quotientDescendEnd S T hS ∘ₗ (B.quotient S).representation g) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  exact congrArg S.toSubmodule.mkQ (LinearMap.congr_fun (hT g) x)

end Quotients

section FiniteLength

open Classification

/-- The twisted distribution of an admissible finite-length representation with a
`χ`-twisted endomorphism lies in every subspace containing the twisted distributions of all
`χ`-twisted endomorphisms of its irreducible subquotients. -/
def CharacterTwistedDistributionConstituentSpanStatement : Prop :=
  ∀ {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (χ : G → ℂ), (∀ g, χ g ≠ 0) → ∀ (L : Submodule ℂ (Distribution G))
    (B : SmoothRep.{0,uG,z} ℂ G) (hB : B.IsAdmissible), B.HasFiniteLength →
    ∀ T : Module.End ℂ B, (∀ g, B.representation g ∘ₗ T = χ g • (T ∘ₗ B.representation g)) →
      (∀ (D : SmoothRep.{0,uG,z} ℂ G) (hD : D.IsAdmissible),
        D.IsIrreducible → SmoothRep.IsSubquotient D B →
        ∀ A : Module.End ℂ D, (∀ g, D.representation g ∘ₗ A = χ g • (A ∘ₗ D.representation g)) →
          twistedDistribution μ D.representation hD A ∈ L) →
      twistedDistribution μ B.representation hB T ∈ L

/-- Remove the socle of each quotient, which a `χ`-twisted endomorphism maps into itself, and
use additivity of twisted traces. -/
theorem twistedDistribution_mem_of_finiteLength_character :
    CharacterTwistedDistributionConstituentSpanStatement.{uG,z} := by
  intro G _ _ _ _ _ _ _ _ μ _ _ χ hχ L B hB hfin T hT hspan
  classical
  have hcofinal (U : OpenSubgroup G) :
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
    obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨K, hK, hKU⟩
  have hBnoeth := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := B.representation)
  have hWF : WellFounded (fun S T : Subrepresentation B.representation => T < S) :=
    e.dual.toOrderEmbedding.wellFounded hBnoeth.wf
  have hQ (S : Subrepresentation B.representation) :
      ∀ (Q : SmoothRep.{0,uG,z} ℂ G) (hQadm : Q.IsAdmissible)
        (p : B.representation.IntertwiningMap Q.representation),
        Function.Surjective p → p.ker = S →
        ∀ T' : Module.End ℂ Q,
          (∀ g, Q.representation g ∘ₗ T' = χ g • (T' ∘ₗ Q.representation g)) →
          twistedDistribution μ Q.representation hQadm T' ∈ L := by
    induction S using hWF.induction with
    | h S ih =>
      intro Q hQadm p hp hker T' hT'
      cases subsingleton_or_nontrivial Q with
      | inl hz =>
        have hzero : twistedDistribution μ Q.representation hQadm T' = 0 := by
          apply LinearMap.ext
          intro f
          let t := Character.finiteRankIntegratedAction μ Q.representation hQadm f
          let b : finiteRankEnd Q := ⟨t.val.comp T', t.property.comp_right T'⟩
          change FiniteRankEnd.trace b = 0
          have hb : b = 0 := Subtype.ext (LinearMap.ext fun _ => hz.elim _ _)
          rw [hb, map_zero]
        exact hzero.symm ▸ L.zero_mem
      | inr hn =>
        have hfQ : Q.HasFiniteLength :=
          hfin.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ p) hp
        let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfQ).2
        let R := socle Q.representation
        let U := Q.subrepresentation R
        let C := Q.quotient R
        let j : U.representation.IntertwiningMap Q.representation := SmoothRep.hom (Q.subtype R)
        let q : Q.representation.IntertwiningMap C.representation := SmoothRep.hom (Q.mkQ R)
        have hj := Q.subtype_injective R
        have hq := Q.mkQ_surjective R
        have hseq : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
          change LinearMap.range R.toSubmodule.subtype = LinearMap.ker R.toSubmodule.mkQ
          rw [Submodule.range_subtype, Submodule.ker_mkQ]
        obtain ⟨hU, hC⟩ :=
          (isAdmissible_iff_of_shortExact hcofinal j q hj hq hseq Q.isSmooth).mp hQadm
        have hR : ∀ v ∈ R.toSubmodule, T' v ∈ R.toSubmodule := fun v hv =>
          map_socle_le_of_character_twisted χ hχ T' hT' (Submodule.mem_map_of_mem hv)
        let TS := subrepresentationRestrictEnd R T' hR
        let TC := quotientDescendEnd R T' hR
        have hTS := subrepresentationRestrictEnd_twisted (hS := hR) χ hT'
        have hTC := quotientDescendEnd_twisted (hS := hR) χ hT'
        have hT := twistedDistribution_shortExact μ hU hQadm hC j q hj hq hseq
          TS T' TC (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
        rw [hT]
        apply L.add_mem
        · have hUfin : U.HasFiniteLength := hfQ.of_injective
            (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ j) hj
          let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hUfin).1
          let : IsSemisimpleModule (MonoidAlgebra ℂ G) U.representation.asModule :=
            isSemisimpleModule_socle Q.representation
          refine twistedDistribution_mem_of_semisimple_character μ χ L U hU TS hTS ?_
          rintro D hD hirr ⟨i, hi⟩ AD hAD
          apply hspan D hD hirr _ AD hAD
          exact CuspidalProductContragredient.isSubquotient_of_injective_of_surjective
            (i ≫ Q.subtype R) (hj.comp hi) (SmoothRep.ofHom p) hp
        · let p' := q.comp p
          have hlt : S < p'.ker := by
            rw [← hker]
            have hle : p.ker ≤ p'.ker := by
              intro x hx
              change p x = 0 at hx
              change q (p x) = 0
              rw [hx, map_zero]
            refine lt_of_le_of_ne hle ?_
            intro heq
            have hRne : R.toSubmodule ≠ ⊥ := fun h =>
              socle_ne_bot_of_artinian (ρ := Q.representation)
                (Subrepresentation.toSubmodule_injective h)
            obtain ⟨v, hv, hvne⟩ := R.toSubmodule.ne_bot_iff.mp hRne
            obtain ⟨x, hx⟩ := hp v
            have hxp : x ∈ p'.ker := by
              change R.toSubmodule.mkQ (p x) = 0
              rw [hx]
              exact (Submodule.Quotient.mk_eq_zero (p := R.toSubmodule)).mpr hv
            have hx0 : p x = 0 := show x ∈ p.ker from heq ▸ hxp
            exact hvne (hx.symm.trans hx0)
          exact ih p'.ker hlt C hC p' (hq.comp hp) rfl TC hTC
  exact hQ _ B hB (Representation.IntertwiningMap.id B.representation) Function.surjective_id rfl
    T hT

end FiniteLength

end Langlands.BaseChange
