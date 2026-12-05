import Langlands.BaseChange.TwistedCharacter.Head

/-! # Traces twisted by a character: finite length and canonical heads

For a character `χ : G →* ℂˣ`, a `χ`-twisting isomorphism of `ρ` is an equivalence
`A : χ ⊗ ρ ≅ ρ`, that is `A ∘ (χ(g) ρ(g)) = ρ(g) ∘ A`. This module proves the analogues for
such operators of the results of `Langlands.BaseChange.TwistedCharacter.Devissage`,
`Langlands.BaseChange.TwistedCharacter.Head` and
`Langlands.BaseChange.TwistedCharacter.EquivariantLine`, which treat twisting by a group
automorphism. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Classification HarmonicAnalysis MeasureTheory CategoryTheory

universe uG uV uW z

section Algebra

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- A `χ`-twisting isomorphism satisfies `A (ρ g v) = χ(g)⁻¹ • ρ g (A v)`. -/
theorem characterTwistEquiv_apply_rep (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) (g : G)
    (v : V) : A (ρ g v) = (((χ g)⁻¹ : ℂˣ) : ℂ) • ρ g (A v) := by
  have h : A ((χ g : ℂ) • ρ g v) = ρ g (A v) :=
    Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap g v
  rw [map_smul] at h
  rw [← h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The inverse of a `χ`-twisting isomorphism is a `χ⁻¹`-twisting isomorphism. -/
def characterTwistInverseEquiv (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) :
    (twist χ⁻¹ ρ).Equiv ρ :=
  Representation.Equiv.mk A.toLinearEquiv.symm fun g => by
    ext v
    apply A.injective
    change A.toLinearEquiv (A.toLinearEquiv.symm ((((χ⁻¹ : G →* ℂˣ) g : ℂˣ) : ℂ) • ρ g v)) =
      A.toLinearEquiv (ρ g (A.toLinearEquiv.symm v))
    rw [LinearEquiv.apply_symm_apply]
    change _ = A (ρ g (A.symm v))
    rw [characterTwistEquiv_apply_rep χ A, A.apply_symm_apply, MonoidHom.inv_apply]

theorem characterTwistInverseEquiv_toLinearMap (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) :
    (characterTwistInverseEquiv χ A).toLinearMap = A.symm.toLinearMap :=
  rfl

private theorem map_socle_le_of_characterTwist (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) :
    (socle ρ).toSubmodule.map A.toLinearMap ≤ (socle ρ).toSubmodule := by
  rw [Submodule.map_le_iff_le_comap]
  change sSup (irreducibleImages ρ) ≤ _
  apply sSup_le
  rintro _ ⟨W, hW, hM, π, j, hπ, hj, rfl⟩ _ ⟨x, rfl⟩
  let := hW
  let := hM
  let i : Representation.IntertwiningMap (twist χ π) ρ :=
    ⟨A.toLinearMap ∘ₗ j.toLinearMap, fun g => by
      ext x
      change A (j ((χ g : ℂ) • π g x)) = ρ g (A (j x))
      rw [map_smul, Representation.IntertwiningMap.isIntertwining _ _ j g x]
      exact Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap g (j x)⟩
  have hirr := (isIrreducible_twist_iff χ π).mpr hπ
  exact range_le_socle _ hirr i (A.injective.comp hj) ⟨x, rfl⟩

/-- A `χ`-twisting isomorphism maps the canonical socle onto itself. -/
theorem map_socle_eq_of_characterTwist (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) :
    (socle ρ).toSubmodule.map A.toLinearMap = (socle ρ).toSubmodule := by
  refine le_antisymm (map_socle_le_of_characterTwist χ A) ?_
  intro v hv
  exact ⟨A.symm v, map_socle_le_of_characterTwist χ⁻¹ (characterTwistInverseEquiv χ A)
    ⟨v, hv, rfl⟩, A.apply_symm_apply v⟩

private theorem map_headKernel_le_of_characterTwist (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) :
    (headKernel ρ).toSubmodule.map A.toLinearMap ≤ (headKernel ρ).toSubmodule := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  change A v ∈ (headKernel ρ).toSubmodule
  rw [mem_headKernel_iff] at hv ⊢
  intro W _ _ π hπ q hq
  let qA : ρ.IntertwiningMap (twist χ⁻¹ π) :=
    ⟨q.toLinearMap ∘ₗ A.toLinearMap, fun g => by
      ext x
      change q (A (ρ g x)) = (((χ⁻¹ : G →* ℂˣ) g : ℂˣ) : ℂ) • π g (q (A x))
      rw [characterTwistEquiv_apply_rep χ A, map_smul,
        Representation.IntertwiningMap.isIntertwining _ _ q g (A x), MonoidHom.inv_apply]⟩
  exact hv W (twist χ⁻¹ π) ((isIrreducible_twist_iff χ⁻¹ π).mpr hπ) qA (hq.comp A.surjective)

/-- A `χ`-twisting isomorphism maps the canonical head kernel onto itself. -/
theorem map_headKernel_eq_of_characterTwist (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) :
    (headKernel ρ).toSubmodule.map A.toLinearMap = (headKernel ρ).toSubmodule := by
  refine le_antisymm (map_headKernel_le_of_characterTwist χ A) ?_
  intro v hv
  exact ⟨A.symm v, map_headKernel_le_of_characterTwist χ⁻¹ (characterTwistInverseEquiv χ A)
    ⟨v, hv, rfl⟩, A.apply_symm_apply v⟩

end Algebra

section Quotients

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {B : SmoothRep.{0,uG,z} ℂ G} (χ : G →* ℂˣ) (S : Subrepresentation B.representation)
  (A : (twist χ B.representation).Equiv B.representation)
  (hS : S.toSubmodule.map A.toLinearMap = S.toSubmodule)

/-- Restrict a `χ`-twisting isomorphism to an invariant subrepresentation it preserves. -/
def subrepresentationCharacterTwistEquiv :
    let C := B.subrepresentation S
    (twist χ C.representation).Equiv C.representation :=
  Representation.Equiv.mk
    ((A.toLinearEquiv.submoduleMap S.toSubmodule).trans (LinearEquiv.ofEq _ _ hS)) fun g => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact LinearMap.congr_fun (A.isIntertwining' g) x.val

/-- Descend a `χ`-twisting isomorphism to the quotient by a subrepresentation it preserves. -/
def quotientCharacterTwistEquiv :
    let C := B.quotient S
    (twist χ C.representation).Equiv C.representation :=
  Representation.Equiv.mk (Submodule.Quotient.equiv S.toSubmodule S.toSubmodule A.toLinearEquiv hS)
    fun g => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      intro x
      exact congrArg S.toSubmodule.mkQ (LinearMap.congr_fun (A.isIntertwining' g) x)

end Quotients

section Semisimple

variable {G : Type uG} [Group G] {V : Type z} [AddCommGroup V] [Module ℂ V]

private theorem exists_finite_atom_decomposition' (ρ : Representation ℂ G V)
    [IsNoetherian (MonoidAlgebra ℂ G) ρ.asModule]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule] :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation ρ),
      (∀ i, IsAtom (S i)) ∧ iSupIndep S ∧ ⨆ i, S i = ⊤ := by
  obtain ⟨s, hind, htop, hs⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top
    (MonoidAlgebra ℂ G) ρ.asModule
  have hfin : s.Finite := WellFoundedGT.finite_of_sSupIndep hind
  have := hfin.to_subtype
  let e := Finite.equivFin s
  let O := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  refine ⟨Nat.card s, fun i => O.symm (e.symm i).val,
    fun i => (O.symm.isAtom_iff _).mpr (isSimpleModule_iff_isAtom.mp (hs _ (e.symm i).property)),
    (((sSupIndep_iff s).mp hind).comp e.symm.injective).map_orderIso O.symm, ?_⟩
  rw [← O.symm.map_iSup (fun i => (e.symm i).val), e.symm.iSup_comp (g := fun m : s => m.val),
    ← sSup_eq_iSup', htop, O.symm.map_top]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (χ : G →* ℂˣ) (L : Submodule ℂ (Distribution G))

/-- The trace of a `χ`-twisted intertwining map on a Noetherian semisimple representation lies
in any subspace containing the `χ`-twisted traces of its irreducible subrepresentations. -/
theorem twistedDistribution_mem_of_semisimple_characterTwist (B : SmoothRep.{0,uG,z} ℂ G)
    (hB : B.IsAdmissible) [IsNoetherian (MonoidAlgebra ℂ G) B.representation.asModule]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) B.representation.asModule]
    (T : (twist χ B.representation).IntertwiningMap B.representation)
    (hspan : ∀ (D : SmoothRep.{0,uG,z} ℂ G) (hD : D.IsAdmissible),
      D.IsIrreducible → SmoothRep.IsSubrepresentation D B →
      ∀ A : (twist χ D.representation).Equiv D.representation,
        twistedDistribution μ D.representation hD A.toLinearMap ∈ L) :
    twistedDistribution μ B.representation hB T.toLinearMap ∈ L := by
  classical
  obtain ⟨n, S, hS, hin, htop⟩ := exists_finite_atom_decomposition' B.representation
  let W (i : Fin n) : Type z := (S i).toSubmodule
  let π (i : Fin n) : Representation ℂ G (W i) := (S i).toRepresentation
  let M := Representation.directSum π
  have hint : DirectSum.IsInternal (fun i => (S i).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (FiniteCharacter.iSupIndep_toSubmodule hin) (by
        rw [← Langlands.Subrepresentation.toSubmodule_iSup, htop]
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
  let Ti : (twist χ (π i)).IntertwiningMap (π i) :=
    ⟨(q i).toLinearMap ∘ₗ T.toLinearMap ∘ₗ (j i).toLinearMap, fun g => by
      apply LinearMap.ext
      intro w
      change q i (T (j i ((χ g : ℂ) • π i g w))) = π i g (q i (T (j i w)))
      rw [map_smul, Representation.IntertwiningMap.isIntertwining _ _ (j i) g w]
      have h := Representation.IntertwiningMap.isIntertwining _ _ T g (j i w)
      change T ((χ g : ℂ) • B.representation g (j i w)) = B.representation g (T (j i w)) at h
      rw [h, Representation.IntertwiningMap.isIntertwining _ _ (q i) g]⟩
  have hirr : (π i).IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hS i)
  let := hirr
  let := (isIrreducible_twist_iff χ (π i)).mpr hirr
  rcases Representation.IsIrreducible.bijective_or_eq_zero Ti with hTi | hzero
  · exact hspan (SmoothRep.of (π i) (hπ i).1) (hπ i) hirr
      ⟨SmoothRep.ofHom (j i), Subtype.val_injective⟩ (Ti.ofBijective hTi)
  · change twistedDistribution μ _ _ Ti.toLinearMap ∈ L
    rw [hzero]
    have h0 : twistedDistribution μ (π i) (hπ i) 0 = 0 := by
      ext f
      simp [twistedDistribution_apply, show (⟨0, _⟩ : finiteRankEnd (W i)) = 0 from rfl]
    exact h0.symm ▸ L.zero_mem

/-- The `χ`-twisted trace of an admissible finite-length representation belongs to every
subspace containing the `χ`-twisted traces of its irreducible subquotients. -/
theorem twistedDistribution_mem_of_finiteLength_characterTwist
    (B : SmoothRep.{0,uG,z} ℂ G) (hB : B.IsAdmissible) (hfin : B.HasFiniteLength)
    (A : (twist χ B.representation).Equiv B.representation)
    (hspan : ∀ (D : SmoothRep.{0,uG,z} ℂ G) (hD : D.IsAdmissible),
      D.IsIrreducible → SmoothRep.IsSubquotient D B →
      ∀ A' : (twist χ D.representation).Equiv D.representation,
        twistedDistribution μ D.representation hD A'.toLinearMap ∈ L) :
    twistedDistribution μ B.representation hB A.toLinearMap ∈ L := by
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
        ∀ A' : (twist χ Q.representation).Equiv Q.representation,
          twistedDistribution μ Q.representation hQadm A'.toLinearMap ∈ L := by
    induction S using hWF.induction with
    | h S ih =>
      intro Q hQadm p hp hker A'
      cases subsingleton_or_nontrivial Q with
      | inl hz =>
        have hzero : twistedDistribution μ Q.representation hQadm A'.toLinearMap = 0 := by
          apply LinearMap.ext
          intro f
          let t := Character.finiteRankIntegratedAction μ Q.representation hQadm f
          let b : finiteRankEnd Q := ⟨t.val.comp A'.toLinearMap,
            t.property.comp_right A'.toLinearMap⟩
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
        have hR := map_socle_eq_of_characterTwist χ A'
        let AS := subrepresentationCharacterTwistEquiv χ R A' hR
        let AC := quotientCharacterTwistEquiv χ R A' hR
        have hT := twistedDistribution_shortExact μ hU hQadm hC j q hj hq hseq
          AS.toLinearMap A'.toLinearMap AC.toLinearMap rfl rfl
        rw [hT]
        apply L.add_mem
        · have hUfin : U.HasFiniteLength := hfQ.of_injective
            (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ j) hj
          let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hUfin).1
          let : IsSemisimpleModule (MonoidAlgebra ℂ G) U.representation.asModule :=
            isSemisimpleModule_socle Q.representation
          refine twistedDistribution_mem_of_semisimple_characterTwist μ χ L U hU
            AS.toIntertwiningMap ?_
          rintro D hD hirr ⟨i, hi⟩ AD
          apply hspan D hD hirr _ AD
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
          exact ih p'.ker hlt C hC p' (hq.comp hp) rfl AC
  exact hQ _ B hB (Representation.IntertwiningMap.id B.representation) Function.surjective_id rfl A

end Semisimple

section Line

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant] {V : Type uV} {W : Type uW}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- On equivalent irreducible admissible representations, arbitrary `χ`-twisting isomorphisms
give proportional twisted distributions. -/
theorem exists_twistedDistribution_eq_smul_of_equiv_characterTwist (χ : G →* ℂˣ)
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hπ : IsAdmissible π) (e : ρ.Equiv π)
    (A : (twist χ ρ).Equiv ρ) (A' : (twist χ π).Equiv π) :
    ∃ a : ℂ, twistedDistribution μ π hπ A'.toLinearMap =
      a • twistedDistribution μ ρ hρ A.toLinearMap := by
  let B : (twist χ ρ).Equiv ρ := ((twistEquiv χ e).trans A').trans e.symm
  let T : ρ.IntertwiningMap ρ := B.toIntertwiningMap.comp A.symm.toIntertwiningMap
  obtain ⟨a, ha, _⟩ := admissibleSchur_scalarEndomorphism ρ hρ hirr T
  have hB : B.toLinearMap = a • A.toLinearMap := by
    ext v
    have h := congrArg (fun f : ρ.IntertwiningMap ρ => f (A v)) ha
    change B (A.symm (A v)) = a • (A v) at h
    rw [A.symm_apply_apply] at h
    exact h
  have he := twistedDistribution_eq_of_equivariant μ π hπ ρ hρ A'.toLinearMap B.toLinearMap
    e.symm.toLinearEquiv (fun g w => e.symm.toIntertwiningMap.isIntertwining _ _ g w) (by
      intro w
      change e.symm (A' w) = e.symm (A' (e (e.symm w)))
      rw [e.apply_symm_apply])
  rw [hB, twistedDistribution_smul] at he
  exact ⟨a, he⟩

end Line

section Head

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (χ : G →* ℂˣ) (L : Submodule ℂ (Distribution G))

/-- If a subspace contains the `χ`-twisted trace of an admissible finite-length
representation and the `χ`-twisted traces of all irreducible subquotients of its head kernel,
it contains the `χ`-twisted trace of its irreducible head with any `χ`-twisting isomorphism. -/
theorem twistedDistribution_mem_of_irreducibleHead_characterTwist
    (B : SmoothRep.{0,uG,uV} ℂ G) (hB : B.IsAdmissible) (hBfin : B.HasFiniteLength)
    (A : (twist χ B.representation).Equiv B.representation)
    (hA : twistedDistribution μ B.representation hB A.toLinearMap ∈ L)
    (π : SmoothRep.{0,uG,uV} ℂ G) (hπ : π.IsAdmissible)
    (hhead : IsIrreducibleHead B.representation π.representation)
    (Aπ : (twist χ π.representation).Equiv π.representation)
    (hspan : ∀ (D : SmoothRep.{0,uG,uV} ℂ G) (hD : D.IsAdmissible), D.IsIrreducible →
      SmoothRep.IsSubquotient D (B.subrepresentation (headKernel B.representation)) →
      ∀ AD : (twist χ D.representation).Equiv D.representation,
        twistedDistribution μ D.representation hD AD.toLinearMap ∈ L) :
    twistedDistribution μ π.representation hπ Aπ.toLinearMap ∈ L := by
  let S := headKernel B.representation
  let K := B.subrepresentation S
  let Q := B.headQuotient
  let i := SmoothRep.hom (B.subtype S)
  let q := SmoothRep.hom B.toHeadQuotient
  have hi := B.subtype_injective S
  have hq := B.toHeadQuotient_surjective
  have hseq : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap := by
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hcofinal (U : OpenSubgroup G) :
      ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ U := by
    obtain ⟨J, hJU, hJ, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨J, hJ, hJU⟩
  obtain ⟨hK, hQ⟩ := (isAdmissible_iff_of_shortExact hcofinal i q hi hq hseq B.isSmooth).mp hB
  have hS := map_headKernel_eq_of_characterTwist χ A
  let AK := subrepresentationCharacterTwistEquiv χ S A hS
  let AQ := quotientCharacterTwistEquiv χ S A hS
  have hKfin : K.HasFiniteLength := hBfin.of_injective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i) hi
  have hKL := twistedDistribution_mem_of_finiteLength_characterTwist μ χ L K hK hKfin AK hspan
  have hT : twistedDistribution μ B.representation hB A.toLinearMap =
      twistedDistribution μ K.representation hK AK.toLinearMap +
        twistedDistribution μ Q.representation hQ AQ.toLinearMap :=
    twistedDistribution_shortExact μ hK hB hQ i q hi hq hseq
      AK.toLinearMap A.toLinearMap AQ.toLinearMap rfl rfl
  have hQL : twistedDistribution μ Q.representation hQ AQ.toLinearMap ∈ L := by
    rw [hT] at hA
    simpa only [add_sub_cancel_left] using L.sub_mem hA hKL
  obtain ⟨e⟩ := hhead.nonempty_headEquiv
  have hQirr : Q.representation.IsIrreducible := hhead.isIrreducibleHead_head.1
  obtain ⟨c, hc⟩ := exists_twistedDistribution_eq_smul_of_equiv_characterTwist μ χ hQ hQirr hπ e
    AQ Aπ
  rw [hc]
  exact L.smul_mem c hQL

end Head

end Langlands.BaseChange
