import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.WeylMatrices
import Langlands.Group.GL.Transvection

/-! # The standard simple intertwiner at a trivial root character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open Induction (LeftQuotient quotientMap)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The power lift of an elementary transvection, formed using its parameter
    divided by the coefficient exponent. -/
def kpTransvectionPowerLift {i j : Fin (s + 1)} (hij : i ≠ j) (a : F) : σ.Extension :=
  sectionMap σ (transvectionUnit i j hij ((n : F)⁻¹ * a)) ^ n

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem transvectionUnit_pow {i j : Fin (s + 1)} (hij : i ≠ j) (a : F) (e : ℕ) :
    transvectionUnit i j hij a ^ e = transvectionUnit i j hij ((e : F) * a) := by
  induction e with
  | zero =>
    apply Units.ext
    simp [transvectionUnit, Matrix.transvection]
  | succ e ih =>
    rw [pow_succ, ih]
    apply Units.ext
    change Matrix.transvection i j ((e : F) * a) * Matrix.transvection i j a =
      Matrix.transvection i j (((e + 1 : ℕ) : F) * a)
    rw [Matrix.transvection_mul_transvection_same i j hij, Nat.cast_succ, add_mul, one_mul]

include hn in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpTransvectionPowerLift {i j : Fin (s + 1)} (hij : i ≠ j) (a : F) :
    projection σ (kpTransvectionPowerLift σ hij a) = transvectionUnit i j hij a := by
  rw [kpTransvectionPowerLift, map_pow, projection_sectionMap, transvectionUnit_pow,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The diagonal lift in the finite induction comparison, obtained from
    the rank-one Gauss decomposition by removing the two root factors. -/
def kpSimpleResidueChangeLift (g : σ.Extension) (i : Fin s) (x : Fˣ) : σ.Extension :=
  let hij := (Fin.castSucc_lt_succ (i := i)).ne
  g⁻¹ * kpTransvectionPowerLift σ hij (x : F) *
    kpTransvectionPowerLift σ hij.symm (-((x : F)⁻¹)) *
    kpTransvectionPowerLift σ hij (x : F)

include hn in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal part projects to the entries `-x⁻¹,x` in the two simple-root positions. -/
theorem projection_kpSimpleResidueChangeLift (g : σ.Extension) (i : Fin s) (x : Fˣ)
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) :
    projection σ (kpSimpleResidueChangeLift σ g i x) =
      diagonalUnits (fun j => if j = i.castSucc then -x⁻¹ else if j = i.succ then x else 1) := by
  simp only [kpSimpleResidueChangeLift, map_mul, map_inv, hg, projection_kpTransvectionPowerLift σ hn,
    GeneralLinear.permutation_inv, simpleSwap, Equiv.swap_inv]
  let a := i.castSucc
  let b := i.succ
  have hab : a ≠ b := (Fin.castSucc_lt_succ (i := i)).ne
  have entry (M : Matrix (Fin (s + 1)) (Fin (s + 1)) F) (p q j k : Fin (s + 1)) (t : F) :
      (M * Matrix.transvection j k t) p q = M p q + if q = k then t * M p j else 0 := by
    by_cases h : q = k
    · subst q
      rw [Matrix.mul_transvection_apply_same, ite_eq_left rfl]
    · rw [Matrix.mul_transvection_apply_of_ne j k p q h, ite_eq_right h, add_zero]
  apply Units.ext
  ext p q
  change (((permutation (s + 1) F (Equiv.swap a b)).val * Matrix.transvection a b (x : F)) *
    Matrix.transvection b a (-(x : F)⁻¹) * Matrix.transvection a b (x : F)) p q =
    (diagonalUnits (fun j => if j = a then -x⁻¹ else if j = b then x else 1)).val p q
  simp only [entry, GeneralLinear.permutation_entry, GeneralLinear.Iwasawa.diagonalUnits_val,
    Matrix.diagonal_apply]
  rcases eq_or_ne q a with rfl | hqa
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hab,
      ite_false, ite_true, add_zero]
    rcases eq_or_ne p a with rfl | hpa
    · simp [hab.symm]
    · rcases eq_or_ne p b with rfl | hpb
      · simp [hab, hab.symm, x.ne_zero]
      · simp [hpa, hpa.symm, hpb.symm]
  · rcases eq_or_ne q b with rfl | hqb
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hab, hab.symm,
        ite_false, ite_true, add_zero]
      rcases eq_or_ne p a with rfl | hpa
      · simp [hab, hab.symm, x.ne_zero]
      · rcases eq_or_ne p b with rfl | hpb
        · simp [hab, hab.symm, x.ne_zero]
        · simp [hpa.symm, hpb, hpb.symm]
    · have hq := Equiv.swap_apply_of_ne_of_ne hqa hqb
      by_cases hpq : p = q
      · subst p
        simp [hqa, hqb, hq]
      · simp [hqa, hqb, hq, hpq, Ne.symm hpq]

include hn in
/-- The diagonal lift `γ_x` as an element of the covered torus: its projection is
    the singleton-Levi diagonal with entries `-x⁻¹,x` in the simple-root positions. -/
def kpSimpleResidueTorusLift (g : σ.Extension) (i : Fin s)
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (x : Fˣ) :
    leviPreimage (BlockShape.singletons (s + 1)) σ :=
  ⟨kpSimpleResidueChangeLift σ g i x,
    ⟨GeneralLinear.BlockShape.singletonLevi F
        (fun j => if j = i.castSucc then -x⁻¹ else if j = i.succ then x else 1), by
      rw [projection_kpSimpleResidueChangeLift σ hn g i x hg]
      exact Units.ext (by
        rw [GeneralLinear.BlockShape.leviEmbedding_singletonLevi_val,
          GeneralLinear.Iwasawa.diagonalUnits_val])⟩⟩

open Classical in
/-- The finite change-of-inducing-data operator, the residue expansion of the
    pole-cleared simple intertwiner over the classes of `Fˣ` modulo `n`-th powers,
    and their composition, with total mass `A₀` on the finite coset space. -/
def KPRankOneIdentityResidueAtCover
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (P : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin s) (g : σ.Extension) (hg : projection σ g = permutation (s + 1) F (simpleSwap i)),
    kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1 →
    let Q := P.weylTwist hg
    let L := Q.subgroup.comap P.subgroup.subtype
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    let T := kpParabolicTriple σ D hn (BlockShape.singletons (s + 1))
    let γ := kpSimpleResidueTorusLift σ hn g i hg
    Q.centralCharacter = P.centralCharacter ∧
    ∃ (fin : Fintype (LeftQuotient L)) (x : Fˣ),
    letI := fin
    ∀ (A₀ : ℝ), 0 < A₀ →
    ∃ A : KPPrincipalSeriesIntertwiner hn Q P,
      (∀ (rep : LeftQuotient L → P.subgroup), (∀ y, quotientMap L (rep y) = y) →
        ∀ (f : (Q.principalSeries hn).obj) (z : σ.Extension),
          P.scalarValue hn (A f) z =
            ((A₀ : ℂ) / (Fintype.card (LeftQuotient L) : ℂ)) *
              (LocalField.residueNormalizedAbsoluteValue F (x : F) : ℂ)⁻¹ *
              ∑ y : LeftQuotient L,
                ((P.character (rep y) : ℂ) * (T.halfModulus (rep y).val : ℂ))⁻¹ *
                  Q.scalarValue hn f ((γ x).val⁻¹ * (rep y).val.val * z)) ∧
      ∀ (R : Finset Fˣ), (∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
          ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q) →
      ∀ (ϖ : Fˣ) (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ),
      letI : MeasurableSpace F := borel F
      ∀ (μF : Measure F), μF.IsAddHaarMeasure →
      ∀ (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)),
        IsKPIntertwiningHaarMeasure σ D hn μF (simpleSwap i) g μ →
        ∀ J : KPPrincipalSeriesIntertwiner hn P Q,
          IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ hg μ J →
          let m := (μF (FML.ringOfIntegers F : Set F)).toReal
          let d := kpInverseTateFactor ϖ (kpAbsoluteValueCharacter F)
          let κ := (m : ℂ) * (n : ℂ)⁻¹ * (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ)
          (∀ (f : (P.principalSeries hn).obj) (z : σ.Extension),
            Q.scalarValue hn (J f) z =
              d * κ * ∑ ξ ∈ R, (LocalField.residueNormalizedAbsoluteValue F (ξ : F) : ℂ) *
                P.scalarValue hn f ((γ ξ).val * z)) ∧
          A.comp J = (d * κ * (A₀ : ℂ) *
              ∑ ξ ∈ R, if h : γ ξ * (γ x)⁻¹ ∈ P.subgroup then (P.character ⟨_, h⟩ : ℂ) else 0) •
            Representation.IntertwiningMap.id (P.principalSeries hn).obj.representation

/-- Kazhdan–Patterson, Lemma I.2.5 and the residue expansion in its proof,
    expressed using the value of the pole-cleared standard integral at the
    trivial simple-root character. The composition scalar keeps every class
    `ξ` with `γ_ξ γ_x⁻¹` in the inducing group, not only `ξ = x`. -/
def KPRankOneIdentityResidueStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (s n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection (s + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (s + 1) F))
      (ψ : (typeASteinbergProjection (s + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ (D : LocalSplitData (projection σ)) hσ, KPRankOneIdentityResidueAtCover σ D hn H c hA hσ

end Langlands.KazhdanPatterson
