import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.TwistedLeviJacquetDevissage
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

open private exists_finite_atom_resolution from Langlands.BaseChange.TwistedLeviJacquetDevissage

/-- A Noetherian semisimple representation has a finite resolution of the identity by
inclusions of irreducible subrepresentations and equivariant projections. -/
theorem exists_irreducible_diagonal_resolution (ρ : Representation ℂ G V)
    [IsNoetherian (MonoidAlgebra ℂ G) ρ.asModule]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule] :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation ρ)
      (q : ∀ i, ρ.IntertwiningMap (S i).toRepresentation),
      (∀ i, IsAtom (S i)) ∧
        ∑ i, (S i).toSubmodule.subtype ∘ₗ (q i).toLinearMap = LinearMap.id :=
  exists_finite_atom_resolution ρ

/-- Equivariant inclusions and projections preserve scalar covariance on each diagonal
component of an endomorphism. -/
theorem characterTwistedEnd_diagonal_covariance {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (χ : G → ℂ) {T : Module.End ℂ V}
    (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g))
    (j : π.IntertwiningMap ρ) (q : ρ.IntertwiningMap π) (g : G) :
    π g ∘ₗ (q.toLinearMap ∘ₗ T ∘ₗ j.toLinearMap) =
      χ g • ((q.toLinearMap ∘ₗ T ∘ₗ j.toLinearMap) ∘ₗ π g) := by
  apply LinearMap.ext
  intro w
  change π g (q (T (j w))) = χ g • q (T (j (π g w)))
  rw [j.isIntertwining, ← q.isIntertwining, ← map_smul]
  exact congrArg q (LinearMap.congr_fun (hT g) (j w))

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
  obtain ⟨n, S, q, hS, hsum⟩ := exists_irreducible_diagonal_resolution B.representation
  let π (i : Fin n) := (S i).toRepresentation
  let j (i : Fin n) : (π i).IntertwiningMap B.representation :=
    ⟨(S i).toSubmodule.subtype, fun _ => rfl⟩
  have hπ (i : Fin n) : IsAdmissible (π i) :=
    isAdmissible_of_injective (j i) Subtype.val_injective hB
  rw [twistedDistribution_eq_sum_diagonal μ _ hB π hπ j q hsum]
  apply L.sum_mem
  intro i _
  have hirr : (π i).IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hS i)
  exact hspan (SmoothRep.of (π i) (hπ i).1) (hπ i) hirr
    ⟨SmoothRep.ofHom (j i), Subtype.val_injective⟩ _
    (characterTwistedEnd_diagonal_covariance χ hT (j i) (q i))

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

/-- A property of admissible representations with scalar-covariant endomorphisms extends
through the socle filtration of a finite-length representation if it holds for the zero
module and semisimple subrepresentations of its quotients and passes through extensions. -/
def CharacterTwistedEndSocleInductionStatement : Prop :=
  ∀ {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (χ : G → ℂ), (∀ g, χ g ≠ 0) →
    ∀ (B : SmoothRep.{0,uG,z} ℂ G) (hB : B.IsAdmissible), B.HasFiniteLength →
    ∀ (P : (Q : SmoothRep.{0,uG,z} ℂ G) → Q.IsAdmissible →
      (T : Module.End ℂ Q) →
      (∀ g, Q.representation g ∘ₗ T = χ g • (T ∘ₗ Q.representation g)) → Prop),
      (∀ (Q : SmoothRep.{0,uG,z} ℂ G) hQ T hT, Subsingleton Q → P Q hQ T hT) →
      (∀ Q hQ, Q.HasFiniteLength →
        IsSemisimpleModule (MonoidAlgebra ℂ G) Q.representation.asModule →
        (∃ C, SmoothRep.IsSubrepresentation Q C ∧ SmoothRep.IsQuotient C B) →
        ∀ T hT, P Q hQ T hT) →
      (∀ (Q : SmoothRep.{0,uG,z} ℂ G) (hQ : Q.IsAdmissible)
        (R : Subrepresentation Q.representation)
        (hU : (Q.subrepresentation R).IsAdmissible) (hC : (Q.quotient R).IsAdmissible)
        (T : Module.End ℂ Q)
        (hT : ∀ g, Q.representation g ∘ₗ T = χ g • (T ∘ₗ Q.representation g))
        (hR : ∀ v ∈ R.toSubmodule, T v ∈ R.toSubmodule),
        P (Q.subrepresentation R) hU (subrepresentationRestrictEnd R T hR)
          (subrepresentationRestrictEnd_twisted (hS := hR) χ hT) →
        P (Q.quotient R) hC (quotientDescendEnd R T hR)
          (quotientDescendEnd_twisted (hS := hR) χ hT) →
        P Q hQ T hT) →
      ∀ T hT, P B hB T hT

theorem characterTwistedEnd_socle_induction : CharacterTwistedEndSocleInductionStatement.{uG,z} := by
  intro G _ _ _ _ _ _ χ hχ B hB hfin P hzero hsemisimple hextension
  classical
  have hcofinal (U : OpenSubgroup G) :
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
    obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨K, hK, hKU⟩
  have hBnoeth := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := B.representation)
  have hWF : WellFounded (fun S T : Subrepresentation B.representation => T < S) :=
    e.dual.toOrderEmbedding.wellFounded hBnoeth.wf
  have hquotient (S : Subrepresentation B.representation) :
      ∀ (Q : SmoothRep.{0,uG,z} ℂ G) (hQ : Q.IsAdmissible)
        (p : B.representation.IntertwiningMap Q.representation),
        Function.Surjective p → p.ker = S →
        ∀ T hT, P Q hQ T hT := by
    induction S using hWF.induction with
    | h S ih =>
      intro Q hQ p hp hker T hT
      cases subsingleton_or_nontrivial Q with
      | inl hz => exact hzero Q hQ T hT hz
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
          (isAdmissible_iff_of_shortExact hcofinal j q hj hq hseq Q.isSmooth).mp hQ
        have hR : ∀ v ∈ R.toSubmodule, T v ∈ R.toSubmodule := fun v hv =>
          map_socle_le_of_character_twisted χ hχ T hT (Submodule.mem_map_of_mem hv)
        apply hextension Q hQ R hU hC T hT hR
        · have hfU : U.HasFiniteLength := hfQ.of_injective
            (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ j) hj
          exact hsemisimple U hU hfU (isSemisimpleModule_socle Q.representation)
            ⟨Q, ⟨Q.subtype R, hj⟩, ⟨SmoothRep.ofHom p, hp⟩⟩ _ _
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
          exact ih p'.ker hlt C hC p' (hq.comp hp) rfl _ _
  exact hquotient _ B hB (Representation.IntertwiningMap.id B.representation)
    Function.surjective_id rfl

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
  refine characterTwistedEnd_socle_induction χ hχ B hB hfin
    (fun Q hQ T₀ _ => twistedDistribution μ Q.representation hQ T₀ ∈ L) ?_ ?_ ?_ T hT
  · intro Q hQ T₀ _ hz
    have hzero : twistedDistribution μ Q.representation hQ T₀ = 0 := by
      apply LinearMap.ext
      intro f
      let t := Character.finiteRankIntegratedAction μ Q.representation hQ f
      let b : finiteRankEnd Q := ⟨t.val.comp T₀, t.property.comp_right T₀⟩
      change FiniteRankEnd.trace b = 0
      have hb : b = 0 := Subtype.ext (LinearMap.ext fun _ => hz.elim _ _)
      rw [hb, map_zero]
    exact hzero.symm ▸ L.zero_mem
  · rintro Q hQ hlen hsemi ⟨C, ⟨i, hi⟩, ⟨p, hp⟩⟩ T₀ hT₀
    let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).1
    let := hsemi
    refine twistedDistribution_mem_of_semisimple_character μ χ L Q hQ T₀ hT₀ ?_
    rintro D hD hirr ⟨j, hj⟩ A hA
    exact hspan D hD hirr
      (CuspidalProductContragredient.isSubquotient_of_injective_of_surjective
        (j ≫ i) (hi.comp hj) p hp) A hA
  · intro Q hQ R hU hC T₀ _ hR hsub hquot
    let j := SmoothRep.hom (Q.subtype R)
    let q := SmoothRep.hom (Q.mkQ R)
    have hseq : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
      change LinearMap.range R.toSubmodule.subtype = LinearMap.ker R.toSubmodule.mkQ
      rw [Submodule.range_subtype, Submodule.ker_mkQ]
    rw [twistedDistribution_shortExact μ hU hQ hC j q (Q.subtype_injective R)
      (Q.mkQ_surjective R) hseq (subrepresentationRestrictEnd R T₀ hR) T₀
      (quotientDescendEnd R T₀ hR) (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)]
    exact L.add_mem hsub hquot

end FiniteLength

end Langlands.BaseChange
