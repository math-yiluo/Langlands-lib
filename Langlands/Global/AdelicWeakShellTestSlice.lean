import Langlands.Global.AdelicWeakShellTestFactors
import Langlands.Global.AdelicWeakLeviInductionTerms
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof

/-! # Slice identities for the weak constant terms of a test form on a shell

Let `Φ` be a logarithmically square-integrable automorphic form on `G(𝔸)` and `ψ` a weak
constant term of `Φ` along a standard parabolic `P_J` (Definition 3.7 of P. Delorme, *On the
spectral theorem of Langlands*, Adv. Math. 426 (2023), journal p. 13). The module gives finitely
many logarithmically square-integrable automorphic forms `Φ_l` on the Levi `M_J(𝔸)` and
coefficients `β_l` on the coroot coordinates of the relative split points and `K`, continuous and
of polynomial growth, with three properties:

* at every norm-one Levi point, the normalized Levi slice of `ψ` at the split point with
  coordinates `y` and at `k` is `∑_l β_l(y, k) Φ_l`;
* for every standard index `I ≤ J` and every weak constant term `χ` of `Φ` along `P_I`, there are
  weak constant terms of the `Φ_l` along the intrinsic index of `I` in `M_J` whose combination
  with the same coefficients is the normalized Levi slice of `χ` at every norm-one Levi point;
* every function on `P_J(F) \ G(𝔸)^1` descending from `ψ` has the shell form of
  `WeakShellTestFactorsStatement` (module `Langlands.Global.AdelicWeakShellTestFactors`) with
  these `β_l` and `Φ_l`.

This is the test side of the passage of the proof of Lemma 7.2 (journal p. 29) that applies
Lemma 3.8 (iv) (journal p. 14) and `K`-finiteness to the functions `[Φ^w_Q]_{M_Q,k}`. The forms,
coefficients and both identities come from the Library theorem `weakLeviInductionTerms`, with
the finite exponent decomposition supplied by `adelicNormalizedExponentDecompositionReduction`
applied to `parabolicHarishChandraFiniteness`, and the weighted temperedness by
`weakConstantTermLeviTempered`. The identities are asserted at norm-one Levi points only.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus Automorphic.GroupSchemeFunctions
  InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance weakShellTestSliceAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellTestSliceAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellTestSliceFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "M" => fam.M J
local notation "low" => fam.intrinsicStandardFamily J
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "ΓP" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace ΓP
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "KMinf" => (K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom).comap
  (ofInfinite F M).toMonoidHom
set_option quotPrecheck false in
local notation "rhoM" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM" => fam.leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)
set_option quotPrecheck false in
local notation "hm" => fun y : X => fam.halfModulus J (fam.relativeParabolicSplitPoint J ((e).symm y))

/-- **Slice identities for the weak constant terms of a test form on a shell.** Let `rho` be a
closed matrix embedding of `G` of positive size, `K` a maximal compact subgroup of `G(𝔸)` with
Iwasawa coverage for the minimal standard parabolic (`hK`), such that `K_M` (the preimage of `K`
in `M_J(𝔸)`) is maximal compact in `M_J(𝔸)` with Iwasawa coverage for the minimal parabolic of
the intrinsic family of `M_J`. Let `Φ` be a logarithmically square-integrable automorphic form on
`G(𝔸)` and `ψ` a weak constant term of `Φ` along `P_J` (for the infinite part of `K`). Then
there are finitely many logarithmically square-integrable automorphic forms `Φ_l` on `M_J(𝔸)`
(for the restricted embedding, `K_M` and the smooth structure of `M_J`) and coefficients
`β l y k`, continuous on `X × K` and bounded by `C (1 + ‖y‖)^s`, such that

* for all `y`, `k` and norm-one `m`, `normalizedRelativeLeviSlice y k ψ m = ∑_l β l y k · Φ_l m`;
* for every `I ≤ J` and every weak constant term `χ` of `Φ` along `P_I`, there are weak constant
  terms `weak l` of the `Φ_l` along the intrinsic index of `I` in `M_J` (for the restricted data)
  with `normalizedRelativeLeviSlice y k χ m = ∑_l β l y k · weak l m` for all `y`, `k` and
  norm-one `m`;
* every function `v₀` on `P_J(F) \ G(𝔸)^1` that descends from `ψ` is invariant under the
  unipotent radical in the shell coordinates and, at the split point with coordinates `y`, at `k`
  and at every norm-one Levi point `m`, equals the half-modulus of `P_J` at the split point times
  `∑_l β l y k · Φ_l m`. -/
def WeakShellTestSliceStatement : Prop :=
  0 < N → IsClosedSubgroup rho →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F M KM →
  IsIwasawaCompact ((low).p (low).bot) KM →
  ∀ (Φ ψ : AdelicGroupPoints F G → ℂ),
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψ →
    ∃ (t : ℕ) (β : Fin t → X → K → ℂ) (Φl : Fin t → AdelicGroupPoints F M → ℂ),
      (∀ l, IsLogSquareIntegrableAutomorphicForm F M KM rhoM hsM hcM (Φl l)) ∧
      (∀ l, Continuous (fun p : X × K => β l p.1 p.2)) ∧
      (∃ (Cβ : ℝ) (s : ℕ), 0 ≤ Cβ ∧ ∀ (l : Fin t) (y : X) (k : K),
        ‖β l y k‖ ≤ Cβ * (1 + ‖y‖) ^ s) ∧
      (∀ (y : X) (k : K) (m : normOneSubgroup F M),
        fam.normalizedRelativeLeviSlice y k ψ m.val = ∑ l, β l y k * Φl l m.val) ∧
      (∀ (I : Idx) (hI : I ≤ J) (χ : AdelicGroupPoints F G → ℂ),
        fam.IsWeakConstantTerm hsmooth Kinf rho I Φ χ →
        ∃ weak : Fin t → AdelicGroupPoints F M → ℂ,
          (∀ l, (low).IsWeakConstantTerm hsM KMinf rhoM (Lₗ(I, hI)) (Φl l) (weak l)) ∧
          ∀ (y : X) (k : K) (m : normOneSubgroup F M),
            fam.normalizedRelativeLeviSlice y k χ m.val = ∑ l, β l y k * weak l m.val) ∧
      ∀ v₀ : Y → ℂ, (∀ h : normOneSubgroup F G, v₀ (LeftCosetSpace.mk ΓP h) = ψ h.val) →
        (∀ (r : AdelicSubgroupPoints.adelicPoints F G
              (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
            (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J))
            (m : normOneSubgroup F M) (k : K),
          v₀ (fam.characteristicShellCoordinates J hK ((r, (b, m)), k)) =
            v₀ (fam.characteristicShellCoordinates J hK ((1, (b, m)), k))) ∧
        ∀ (y : X) (k : K) (m : normOneSubgroup F M),
          v₀ (fam.characteristicShellCoordinates J hK ((1, ((e).symm y, m)), k)) =
            hm y * ∑ l, β l y k * Φl l m

/-- The tests, coefficients and both slice identities are those of `weakLeviInductionTerms`
(after reindexing the finite sigma type of test indices by `Fin t`); continuity and the
polynomial bound transfer through the coroot chart of the relative split points, and the shell
form follows from the slice identity as in `weakShellTestFactors`. -/
theorem weakShellTestSlice : fam.WeakShellTestSliceStatement J hK rho hsmooth hcalc := by
  classical
  intro hN hrho hMax hMaxM hKM Φ ψ hΦ hψ
  obtain ⟨I₀, _, ⟨e₀⟩⟩ := (fam.isCompatible J).splitComponent.1.1.1
  let : Fintype I₀ := Fintype.ofFinite I₀
  let σI : ULift (Fin (Fintype.card I₀)) ≃ I₀ := Equiv.ulift.trans (Fintype.equivFin I₀).symm
  let eA : (fam.A J).toGrp ≅
      splitTorus (Spec (CommRingCat.of F)) (ULift (Fin (Fintype.card I₀))) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ σI)
  have hDec : AdelicAutomorphicExponentDecompositionStatement :=
    adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness
  obtain ⟨s, n, test, w, C, D, hC, htest, hw, hwb, hrec, hlow⟩ :=
    fam.weakLeviInductionTerms J rho hsmooth hcalc eA (K := K) hDec weakConstantTermLeviTempered
      hN hrho hK hMax hMaxM hKM Φ ψ hΦ hψ
  let σ := Fintype.equivFin (Σ a : Fin s, Fin (n a))
  let β (l : Fin (Fintype.card (Σ a : Fin s, Fin (n a)))) (y : X) (k : K) : ℂ :=
    w (σ.symm l).1 (σ.symm l).2 ((e).symm y).val k
  let Φl (l : Fin (Fintype.card (Σ a : Fin s, Fin (n a)))) : AdelicGroupPoints F M → ℂ :=
    test (σ.symm l).1 (σ.symm l).2
  have hsum (y : X) (k : K) (f : ∀ a : Fin s, Fin (n a) → AdelicGroupPoints F M → ℂ)
      (m : AdelicGroupPoints F M) :
      ∑ a, ∑ b, w a b ((e).symm y).val k * f a b m =
        ∑ l, β l y k * f (σ.symm l).1 (σ.symm l).2 m := by
    rw [← Fintype.sum_sigma (fun x : Σ a : Fin s, Fin (n a) =>
      w x.1 x.2 ((e).symm y).val k * f x.1 x.2 m)]
    exact (Equiv.sum_comp σ.symm (fun x : Σ a : Fin s, Fin (n a) =>
      w x.1 x.2 ((e).symm y).val k * f x.1 x.2 m)).symm
  obtain ⟨A, hA, hlog⟩ := fam.exists_norm_log_relativeSplit_le J eA
  refine ⟨_, β, Φl, fun l => htest _ _, fun l => ?_, ⟨C * (1 + A) ^ D, D, by positivity,
    fun l y k => ?_⟩, fun y k m => ?_, fun I hI χ hχ => ?_,
    fun v₀ hv => ⟨fun r b m k => ?_, fun y k m => ?_⟩⟩
  · exact (hw (σ.symm l).1 (σ.symm l).2).comp
      (((continuous_subtype_val.comp (e).symm.continuous).comp continuous_fst).prodMk
        continuous_snd)
  · set z := ((e).symm y).val
    have hP0 : 0 ≤ 1 + ‖(positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin (Fintype.card I₀))) eA
        z).toAdd‖ := by positivity
    have hP : 1 + ‖(positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin (Fintype.card I₀))) eA
        z).toAdd‖ ≤ (1 + A) * (1 + ‖y‖) := by
      nlinarith [hlog y, norm_nonneg y]
    calc ‖β l y k‖ ≤ C * (1 + ‖(positiveLogCoordinateEquiv F (fam.A J)
            (ULift (Fin (Fintype.card I₀))) eA z).toAdd‖) ^ D := hwb _ _ _ _
      _ ≤ C * ((1 + A) * (1 + ‖y‖)) ^ D := by gcongr
      _ = C * (1 + A) ^ D * (1 + ‖y‖) ^ D := by rw [mul_pow]; ring
  · rw [hrec y k m]
    exact hsum y k test m.val
  · obtain ⟨weak, hweak, hrecI⟩ := hlow I hI χ hχ
    refine ⟨fun l => weak (σ.symm l).1 (σ.symm l).2, fun l => hweak _ _, fun y k m => ?_⟩
    rw [hrecI y k m]
    exact hsum y k weak m.val
  · exact fam.characteristicShellCoordinates_radical_invariant J hK ψ
      (fun n g => hψ.isAutomorphicOn.1 _
        (Subgroup.mem_sup_left ⟨n, rfl⟩) g) v₀ hv r b m k
  · rw [fam.characteristicShellCoordinates_eq_halfModulus_mul_slice J hK ψ v₀ hv y k m,
      ← fam.normalizedRelativeLeviSlice_eq_slice_zero J y k ψ m.val, hrec y k m]
    congr 1
    exact hsum y k test m.val

end Langlands.Global.StandardParabolicFamily
