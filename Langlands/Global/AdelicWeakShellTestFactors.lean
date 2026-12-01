import Langlands.Global.AdelicCharacteristicShellLeviSlice
import Langlands.Global.AdelicWeakConstantTermLeviTemperedProof

/-! # Factor decompositions of a weak constant term on a proper shell

Let `Φ` be a logarithmically square-integrable automorphic form on `G(𝔸)` and `ψ` a weak constant
term of `Φ` along the standard parabolic `P_J`. Every function `v₀` on the quotient
`P_J(F) \ G(𝔸)^1` that descends from `ψ` is invariant under the adelic points of the unipotent
radical of `P_J`, and on the shell of `J`, at the relative positive split point with coroot
coordinates `y`, at `k ∈ K` and at every norm-one Levi point `m`, it is the half-modulus of
`P_J` at the split point times a finite combination `∑_l β l y k · Φ_l (m)` of logarithmically
square-integrable automorphic forms `Φ_l` on the Levi `M_J(𝔸)`, with coefficients measurable on
the product of the coordinate space and `K` and bounded by a constant times a power of
`1 + ‖y‖`. The forms and coefficients are those of the lower-rank reconstruction
`weakLeviInductionTests`, with temperedness supplied by `weakConstantTermLeviTempered`.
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

private local instance weakShellTestAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellTestAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellTestFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "M" => fam.M J
local notation "low" => fam.intrinsicStandardFamily J
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "ΓP" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace ΓP
local notation "j" => (fam.l J ≫ fam.p J)
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "rhoM" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM" => fam.leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)
set_option quotPrecheck false in
local notation "hm" => fun y : X => fam.halfModulus J (fam.relativeParabolicSplitPoint J ((e).symm y))

/-- The half-modulus of a parabolic does not vanish. -/
private theorem halfModulus_ne_zero_testFactors (b : AdelicGroupPoints F (fam.P J)) :
    fam.halfModulus J b ≠ 0 :=
  parameterPower_ne_zero _ _

/-- **Radical invariance on the shell.** A function on `P_J(F) \ G(𝔸)^1` that descends from a
function on `G(𝔸)` which is left invariant under the adelic points `U_J(𝔸)` of the unipotent
radical takes the same value at the shell coordinates `((r, (b, m)), k)` and `((1, (b, m)), k)`. -/
theorem characteristicShellCoordinates_radical_invariant (f : AdelicGroupPoints F G → ℂ)
    (hf : ∀ (n : AdelicGroupPoints F (fam.U J)) (g : AdelicGroupPoints F G),
      f (map F (fam.U J) G (fam.iU J ≫ fam.p J) n * g) = f g)
    (v₀ : Y → ℂ) (hv : ∀ h : normOneSubgroup F G, v₀ (LeftCosetSpace.mk ΓP h) = f h.val)
    (r : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
    (b : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)) (m : normOneSubgroup F M)
    (k : K) :
    v₀ (fam.characteristicShellCoordinates J hK ((r, (b, m)), k)) =
      v₀ (fam.characteristicShellCoordinates J hK ((1, (b, m)), k)) := by
  rw [characteristicShellCoordinates_eq_mk, characteristicShellCoordinates_eq_mk, hv, hv,
    characteristicShellRepresentative_val, characteristicShellRepresentative_val]
  obtain ⟨n, hn⟩ := r.property
  change AdelicGroupPoints F (fam.U J) at n
  change map F (fam.U J) G (fam.iU J ≫ fam.p J) n = r.val at hn
  simp only [OneMemClass.coe_one, one_mul]
  rw [← hn, mul_assoc]
  exact hf n _

/-- **The shell value of a descended function through its normalized slice.** At the split point
with coordinates `y`, at `k` and at a norm-one Levi point `m`, a function on
`P_J(F) \ G(𝔸)^1` descending from `f` is the half-modulus of `P_J` at the split point times the
normalized relative Levi slice of `f` at the split point `0`, translated by the positive split
point with coordinates `y`. -/
theorem characteristicShellCoordinates_eq_halfModulus_mul_slice (f : AdelicGroupPoints F G → ℂ)
    (v₀ : Y → ℂ) (hv : ∀ h : normOneSubgroup F G, v₀ (LeftCosetSpace.mk ΓP h) = f h.val)
    (y : X) (k : K) (m : normOneSubgroup F M) :
    v₀ (fam.characteristicShellCoordinates J hK ((1, ((e).symm y, m)), k)) =
      hm y * fam.normalizedRelativeLeviSlice (0 : X) k f
        (positivePointMap F M (fam.A J) (fam.a J) ((e).symm y).val * m.val) := by
  rw [← fam.normalizedRelativeLeviSlice_eq_slice_zero J y k f m.val,
    fam.normalizedRelativeLeviSlice_of_mem_normOne J y k f m.property,
    characteristicShellCoordinates_eq_mk, hv, characteristicShellRepresentative_val]
  simp only [OneMemClass.coe_one, one_mul]
  rw [show fam.relativeSplitPoint J ((e).symm y) = fam.relativeSplitAdelicPoint J y from rfl,
    ← mul_assoc, mul_inv_cancel₀ (fam.halfModulus_ne_zero_testFactors J _), one_mul]

omit [NumberField F] in
/-- The restriction of a closed matrix embedding of `G` to the Levi `M_J` through `P_J` is a
closed matrix embedding of `M_J`. -/
theorem isClosedSubgroup_leviRestrict (hrho : IsClosedSubgroup rho) : IsClosedSubgroup rhoM :=
  ((fam.isCompatible J).levi.isClosedSubgroup.comp (fam.isCompatible J).parabolic.isClosedSubgroup).comp
    hrho

/-- **Factor decompositions of a weak constant term on a proper shell.** Let `rho` be a closed
matrix embedding of `G` of positive size, `K` a maximal compact subgroup of `G(𝔸)` with Iwasawa
coverage for the minimal standard parabolic, such that `K_M = K ∩ M_J(𝔸)` (the preimage of `K`
in `M_J(𝔸)`) is maximal compact in `M_J(𝔸)` with Iwasawa coverage for the minimal parabolic of
the intrinsic family of `M_J`. Let `Φ` be a logarithmically square-integrable automorphic form
on `G(𝔸)` and `ψ` a weak constant term of `Φ` along `P_J` (with the infinite part of `K`). Then
there are finitely many logarithmically square-integrable automorphic forms `Φ_l` on `M_J(𝔸)`,
for the restricted embedding, `K_M`, and the smooth structure of `M_J`, and coefficients
`β l y k` on the coroot coordinates `y` of the relative positive split points and `k ∈ K`,
measurable on the product and bounded by `C (1 + ‖y‖)^s`, such that every function `v₀` on
`P_J(F) \ G(𝔸)^1` that descends from `ψ` is invariant under the unipotent radical in the shell
coordinates and, at the split point with coordinates `y`, at `k` and at every norm-one Levi
point `m`, equals the half-modulus of `P_J` at the split point times `∑_l β l y k · Φ_l (m)`. -/
def WeakShellTestFactorsStatement : Prop :=
  0 < N → IsClosedSubgroup rho →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F M KM →
  IsIwasawaCompact ((low).p (low).bot) KM →
  ∀ (Φ ψ : AdelicGroupPoints F G → ℂ),
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψ →
    ∃ (t : ℕ) (β : Fin t → X → K → ℂ) (Φl : Fin t → AdelicGroupPoints F M → ℂ),
      (∀ l, IsLogSquareIntegrableAutomorphicForm F M KM rhoM hsM hcM (Φl l)) ∧
      (∀ l, Measurable (fun p : X × K => β l p.1 p.2)) ∧
      (∃ (Cβ : ℝ) (s : ℕ), 0 ≤ Cβ ∧ ∀ (l : Fin t) (y : X) (k : K),
        ‖β l y k‖ ≤ Cβ * (1 + ‖y‖) ^ s) ∧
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

theorem weakShellTestFactors : fam.WeakShellTestFactorsStatement J hK rho hsmooth hcalc := by
  classical
  intro hN hrho hMax hMaxM hKM Φ ψ hΦ hψ
  obtain ⟨I, _, ⟨e₀⟩⟩ := (fam.isCompatible J).splitComponent.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let σI : ULift (Fin (Fintype.card I)) ≃ I := Equiv.ulift.trans (Fintype.equivFin I).symm
  let eA : (fam.A J).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin (Fintype.card I))) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ σI)
  obtain ⟨s, n, test, w, C, D, hC, htest, hw, hwb, hrec⟩ :=
    fam.weakLeviInductionTests J rho hsmooth hcalc eA (K := K) weakConstantTermLeviTempered hN
      hrho hK hMax hMaxM hKM Φ ψ hΦ hψ
  let σ := Fintype.equivFin (Σ a : Fin s, Fin (n a))
  let β (l : Fin (Fintype.card (Σ a : Fin s, Fin (n a)))) (y : X) (k : K) : ℂ :=
    w (σ.symm l).1 (σ.symm l).2 ((e).symm y).val k
  let Φl (l : Fin (Fintype.card (Σ a : Fin s, Fin (n a)))) : AdelicGroupPoints F M → ℂ :=
    test (σ.symm l).1 (σ.symm l).2
  obtain ⟨A, hA, hlog⟩ := fam.exists_norm_log_relativeSplit_le J eA
  refine ⟨_, β, Φl, fun l => htest _ _, fun l => ?_, ⟨C * (1 + A) ^ D, D, by positivity,
    fun l y k => ?_⟩, fun v₀ hv => ⟨fun r b m k => ?_, fun y k m => ?_⟩⟩
  · have hcont : Continuous (fun p : X × K => w (σ.symm l).1 (σ.symm l).2 ((e).symm p.1).val p.2) :=
      (hw (σ.symm l).1 (σ.symm l).2).comp
        (((continuous_subtype_val.comp (e).symm.continuous).comp continuous_fst).prodMk
          continuous_snd)
    exact hcont.measurable
  · set z := ((e).symm y).val
    have hP0 : 0 ≤ 1 + ‖(positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin (Fintype.card I))) eA
        z).toAdd‖ := by positivity
    have hP : 1 + ‖(positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin (Fintype.card I))) eA
        z).toAdd‖ ≤ (1 + A) * (1 + ‖y‖) := by
      nlinarith [hlog y, norm_nonneg y]
    calc ‖β l y k‖ ≤ C * (1 + ‖(positiveLogCoordinateEquiv F (fam.A J)
            (ULift (Fin (Fintype.card I))) eA z).toAdd‖) ^ D := hwb _ _ _ _
      _ ≤ C * ((1 + A) * (1 + ‖y‖)) ^ D := by gcongr
      _ = C * (1 + A) ^ D * (1 + ‖y‖) ^ D := by rw [mul_pow]; ring
  · exact fam.characteristicShellCoordinates_radical_invariant J hK ψ
      (fun n g => hψ.isAutomorphicOn.1 _
        (Subgroup.mem_sup_left ⟨n, rfl⟩) g) v₀ hv r b m k
  · rw [fam.characteristicShellCoordinates_eq_halfModulus_mul_slice J hK ψ v₀ hv y k m,
      hrec ((e).symm y).val k m]
    congr 1
    rw [← Fintype.sum_sigma (fun x : Σ a : Fin s, Fin (n a) =>
      w x.1 x.2 ((e).symm y).val k * test x.1 x.2 m.val)]
    exact (Equiv.sum_comp σ.symm (fun x : Σ a : Fin s, Fin (n a) =>
      w x.1 x.2 ((e).symm y).val k * test x.1 x.2 m.val)).symm

end Langlands.Global.StandardParabolicFamily
