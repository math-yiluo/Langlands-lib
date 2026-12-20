import Langlands.Endoscopy.Weighted.LocalCompact
import Langlands.Endoscopy.Weighted.LocalOrbitStandardProof
import Langlands.Endoscopy.Weighted.PairedLocalMass

/-! # From paired centralizer measures to compact normalizations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Nonstandard Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The prime-to-residue-characteristic multiple witnessing Haar matching
already implies Galois compatibility in the two character charts. -/
theorem pairedHaar_compatible {A B : BasedDatum} {ψ : Isogeny A B}
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    {e : A.X ≃ₗ[ℤ] geometricCharacters T} {d : B.X ≃ₗ[ℤ] geometricCharacters U}
    {dt : pointMeasure T} {du : pointMeasure U} (h : PairedHaar ψ e d dt du) :
    CompatibleTori ψ e d := by
  obtain ⟨n, _, hn, hf, -⟩ := h
  have hne : n ≠ 0 := by
    intro h0
    exact ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.mp hn) (h0 ▸ dvd_zero _)
  exact compatibleTori_of_multiple hne hf

open RootInduction RationalLie
namespace StableLieFamily
variable {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {σ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {h : IsLevi D σ S} (L : StableLieFamily h π e)

/-- The ambient groups and measures satisfy the measure hypotheses of `TorusLieTower`. -/
theorem allMeasures (b : RegularParameter π σ S) (i : (trivial h).Row) :
    let M := L.data b i
    T2Space M.G ∧ M.dg.Regular ∧ M.dg.IsMulRightInvariant := by
  let C := L.Ci i
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  let : LocallyCompactSpace (rationalPoints C.G) := rationalPoint_locallyCompactSpace F C.G
  let : SecondCountableTopology (rationalPoints C.G) := rationalPoint_secondCountableTopology F C.G
  let : T2Space (rationalPoints C.G) := rationalPoint_t2Space F C.G
  let : MeasurableSpace (rationalPoints C.G) := borel _
  let : BorelSpace (rationalPoints C.G) := ⟨rfl⟩
  refine ⟨rationalPoint_t2Space F C.G, ?_, ?_⟩
  · exact Measure.regular_haarMeasure (K₀ := compactUnit C.B)
  · exact ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
      (BruhatTits.MaximalProP.rationalPoints_modularCharacter_eq_one C.redG) (groupHaar C.B)

variable {b : RegularParameter π σ S} {X : ToralPoint D (SeparableClosure F)}
  {R : L.Chart b X} {dt : pointMeasure R.T}

/-- Use the common torus in the chart to identify the stabilizers in every row. -/
def asTower (hu : L.Uses R dt) : TorusLieTower R.T where
  Index := (trivial h).Row
  tower := (trivial h).tower
  data := L.data b
  hausdorff i := (L.allMeasures b i).1
  regular i := (L.allMeasures b i).2.1
  right i := (L.allMeasures b i).2.2
  ident i := (hu i).choose

theorem asTower_evaluates (hu : L.Uses R dt) :
    (L.asTower hu).Evaluates dt
      (LieSumData.stableValue (trivial h).tower (L.data b) (L.measures b)) :=
  ⟨L.measures b, fun i => (hu i).choose_spec, fun _ => rfl⟩

/-- Keep the induced diagram and its orbits, giving every largest compact
stabilizer subgroup mass one at every regular parameter. -/
def standardize : StableLieFamily h π e :=
  { L with Ui := fun i => (L.Ui i).standardize }

theorem standardize_unramified (hL : L.Unramified) : L.standardize.Unramified :=
  fun i => ⟨(L.Ui i).standardize_integral (hL i).1, (hL i).2⟩

theorem standardize_standard (b : RegularParameter π σ S) :
    ∀ i, (L.standardize.measures b i).Standard :=
  fun i => (L.Ui i).standardize_standard (L.parameter b i)

theorem existsUnique_standard (b : RegularParameter π σ S) :
    ∃! m : ∀ i, (L.data b i).Measures, ∀ i, (m i).Standard := by
  refine ⟨L.standardize.measures b, L.standardize_standard b, ?_⟩
  intro n hn
  funext i
  apply ((L.Ui i).existsUnique_standard (L.parameter b i)).unique
  · exact hn i
  · exact L.standardize_standard b i

end StableLieFamily

variable {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {π : UnramifiedQuotient F Γ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters A}

/-- Change from the matched chart measures to arbitrary standard systems
at the two regular parameters. -/
theorem pairedAt_standard_iff (M : LeviPair ρ) (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
    {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}
    (R : L.Chart b X) (Q : N.Chart c Y)
    {dt : pointMeasure R.T} {du : pointMeasure Q.T}
    (hp : GoodPrime ψ (ringChar 𝓀[F]))
    (hpq : PairedHaar ψ (L.coordinates R) (N.coordinates Q) dt du)
    (hu : L.Uses R dt) (hv : N.Uses Q du)
    {m : ∀ i, (L.data b i).Measures} {n : ∀ j, (N.data c j).Measures}
    (hm : ∀ i, (m i).Standard) (hn : ∀ j, (n j).Standard) (C : ℂ) :
    let a := (torusPositive R.T R.hm.1).relIndex (Plancherel.rationalCommonNormKernel R.T.toGrp)
    let d := (torusPositive Q.T Q.hm.1).relIndex (Plancherel.rationalCommonNormKernel Q.T.toGrp)
    L.stable b = C * N.stable c ↔
    LieSumData.stableValue (trivial M.levi₁).tower (L.data b) m (full M.levi₁) =
      C * ((a : ℂ) / d) *
      LieSumData.stableValue (trivial M.levi₂).tower (N.data c) n (full M.levi₂) :=
  (L.asTower hu).paired_standard_iff ψ (L.coordinates R) (N.coordinates Q) R.hm.1 Q.hm.1
    (N.asTower hv) hp (pairedHaar_compatible hpq) hm hn hpq
    (L.asTower_evaluates hu) (N.asTower_evaluates hv) (full M.levi₁) (full M.levi₂) C

/-- The corrected coefficient on the two entire standardized families. -/
theorem pairedAt_standardize_iff (M : LeviPair ρ) (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
    {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}
    (R : L.Chart b X) (Q : N.Chart c Y)
    {dt : pointMeasure R.T} {du : pointMeasure Q.T}
    (hp : GoodPrime ψ (ringChar 𝓀[F]))
    (hpq : PairedHaar ψ (L.coordinates R) (N.coordinates Q) dt du)
    (hu : L.Uses R dt) (hv : N.Uses Q du) (C : ℂ) :
    let a := (torusPositive R.T R.hm.1).relIndex (Plancherel.rationalCommonNormKernel R.T.toGrp)
    let d := (torusPositive Q.T Q.hm.1).relIndex (Plancherel.rationalCommonNormKernel Q.T.toGrp)
    L.stable b = C * N.stable c ↔
      L.standardize.stable b = C * ((a : ℂ) / d) * N.standardize.stable c :=
  pairedAt_standard_iff M L N R Q hp hpq hu hv
    (m := L.standardize.measures b) (n := N.standardize.measures c)
    (L.standardize_standard b) (N.standardize_standard c) C

/-- Unique compact normalization and comparison for the measure witnesses of `PairedAt`. -/
theorem localCompact
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
    {ρ : CommonAction ψ Γ} {π : UnramifiedQuotient F Γ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (M : LeviPair ρ) (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
    {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}
    (R : L.Chart b X) (Q : N.Chart c Y)
    {dt : pointMeasure R.T} {du : pointMeasure Q.T} :
    LocalCompactStatement M L N R Q (dt := dt) (du := du) := by
  intro hp hpq hu hv
  refine ⟨L.existsUnique_standard b, N.existsUnique_standard c, ?_⟩
  intro m n hm hn C
  exact pairedAt_standard_iff M L N R Q hp hpq hu hv hm hn C

end Langlands.Endoscopy.Weighted
