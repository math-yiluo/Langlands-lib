import Langlands.Endoscopy.Weighted.TameEquivariance
import Langlands.Endoscopy.Weighted.StableOrbit
import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Equivariance and the image of the stable toral labelling -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w s t

variable {D : BasedDatum.{u,v,w}} {S : Set D.I}
  {K : Type s} {k : Type t} [Field K] [Field k]

/-- A label orbit meeting the locus of admissible flags. -/
def LabelOrbit.Admissible (z : LabelOrbit D S k) : Prop :=
  ∃ l, labelOrbit S l = z ∧ ToralAdmissible l

/-- Every depth in a representative is at least `r`. -/
def LabelOrbit.InPiece (r : ℚ) (z : LabelOrbit D S k) : Prop :=
  ∃ l, labelOrbit S l = z ∧ ∀ p ∈ l, r ≤ p.1

theorem labelOrbit_inPiece_iff {r : ℚ} {l : ToralLabel D k} :
    (labelOrbit S l).InPiece r ↔ ∀ p ∈ l, r ≤ p.1 := by
  refine ⟨?_, fun h => ⟨l, rfl, h⟩⟩
  rintro ⟨l', he, h⟩
  obtain ⟨w, _, rfl⟩ := labelOrbit_eq_iff.mp he
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  exact h p hp

theorem toralOrbit_inPiece_iff {P : GradedField K k} {r : ℚ} {X : ToralPoint D K} :
    (toralOrbit S X).InPiece P r ↔ ∀ χ, X χ ∈ P.piece r := by
  refine ⟨?_, fun h => ⟨X, rfl, h⟩⟩
  rintro ⟨Y, he, h⟩
  obtain ⟨w, _, rfl⟩ := toralOrbit_eq_iff.mp he
  exact fun χ => h (w.symm χ)

theorem HasToralLabel.inPiece_iff {P : GradedField K k} {X : ToralPoint D K}
    {l : ToralLabel D k} (h : HasToralLabel P X l) (ha : ToralAdmissible l) (r : ℚ) :
    (∀ χ, X χ ∈ P.piece r) ↔ ∀ p ∈ l, r ≤ p.1 := by
  have hs := h.2
  cases l with
  | nil =>
    rw [ToralSteps] at hs
    simp [hs.1]
  | cons z l =>
    obtain ⟨d, Z⟩ := z
    rw [ToralSteps] at hs
    have hlead := hs.1
    have hdep : (∀ χ, X χ ∈ P.piece r) ↔ r ≤ d := by
      constructor
      · intro hx
        by_contra! hd
        apply hlead.1
        ext χ
        obtain ⟨hm, he⟩ := hlead.2 χ
        rw [← he, LinearMap.zero_apply, P.ker_reduce]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hd) ((P.mem_piece _ _).mp (hx χ))
      · intro hd χ
        obtain ⟨hm, _⟩ := hlead.2 χ
        exact (P.mem_piece _ _).mpr ((WithTop.coe_le_coe.mpr hd).trans ((P.mem_piece _ _).mp hm))
    rw [hdep]
    refine ⟨fun hr p hp => ?_, fun hall => hall (d, Z) List.mem_cons_self⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hr
    · exact hr.trans ((List.pairwise_cons.mp ha.2.1).1 p hmem).le

variable [Finite k] {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {τ : TameOperator k} {σ : Gal(B.tameField/F)}
  {X : ToralPoint D B.tameField} {l : ToralLabel D (AlgebraicClosure k)}

theorem ToralSteps.change (h : ToralSteps P.graded S X l)
    (hsec : TameEquivarianceStatement.{s,t}) (hσ : τ.Realizes B σ) (e : D.datum.Aut) :
    ToralSteps P.graded (e.indexEquiv '' S)
      (changePoint e.weightEquiv (tameValues (B := B) σ) X)
      (changeLabel e.weightEquiv τ.onGrade l) := by
  induction l generalizing S X with
  | nil =>
    rw [ToralSteps] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨LinearMap.ext (fun _ => map_zero σ), Set.image_empty _⟩
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    rw [ToralSteps] at h
    obtain ⟨hlead, Y, hp, ht⟩ := h
    have hr : remainingRoots (e.indexEquiv '' S) (changePoint e.weightEquiv (τ.onGrade r) Z) =
        e.indexEquiv '' remainingRoots S Z := by
      rw [← remainingRoots_weyl]
      ext i
      simp only [remainingRoots, Set.mem_ofPred_eq, changePoint, LinearMap.comp_apply,
        map_eq_zero_iff _ (τ.onGrade_injective r)]
    change ToralSteps _ _ _ ((r, changePoint e.weightEquiv (τ.onGrade r) Z) ::
      changeLabel e.weightEquiv τ.onGrade l)
    rw [ToralSteps, hr]
    refine ⟨⟨?_, ?_⟩, _, ?_, ih ht⟩
    · intro h0
      apply (hlead.weyl e.weightEquiv).1
      ext χ
      apply τ.onGrade_injective r
      rw [LinearMap.zero_apply, map_zero]
      exact LinearMap.congr_fun h0 χ
    · intro χ
      obtain ⟨hm, he⟩ := hlead.2 (e.weightEquiv.symm χ)
      exact ⟨(P.onPiece σ r ⟨_, hm⟩).property,
        (P.reduce_onPiece hsec τ σ hσ r ⟨_, hm⟩).trans (congrArg (τ.onGrade r) he)⟩
    · have hp' := hp.weyl e
      constructor
      · exact fun i hi => congrArg σ (hp'.1 i hi)
      · exact fun χ hχ => (congrArg σ (hp'.2 χ hχ)).trans (map_zero σ)

theorem HasToralLabel.change (h : HasToralLabel P.graded X l)
    (hsec : TameEquivarianceStatement.{s,t}) (hσ : τ.Realizes B σ) (e : D.datum.Aut) :
    HasToralLabel P.graded (changePoint e.weightEquiv (tameValues (B := B) σ) X)
      (changeLabel e.weightEquiv τ.onGrade l) := by
  constructor
  · intro j
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    change σ (weylPoint e.weightEquiv X (D.datum.root (e.indexEquiv i))) ≠ 0
    rw [weylPoint_root]
    exact (map_ne_zero σ).mpr (h.1 i)
  · simpa only [Set.image_univ, Equiv.range_eq_univ] using h.2.change hsec hσ e

variable {o : ToralOrbit D S B.tameField} {z : LabelOrbit D S (AlgebraicClosure k)}
  {ρ : Gal(AlgebraicClosure k/k) →* D.datum.Aut}

/-- The forward map and all filtration bounds on the fixed loci. -/
theorem ToralOrbit.Stable.label (ho : o.Stable ρ B) (hreg : o.Regular)
    (hact : TameOperatorStatement.{s,t}) (hsec : TameEquivarianceStatement.{s,t})
    (halg : ToralAlgorithmStatement.{u,v,w,s,t})
    (hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k)) (P : TameGrading B) :
    ∃ z, z.Admissible ∧ z.Stable ρ ∧ (∀ r, o.InPiece P.graded r ↔ z.InPiece r) ∧
      ∀ y, HasOrbitLabel P.graded o y ↔ z = y := by
  obtain ⟨X, rfl, hX⟩ := hreg
  obtain ⟨l, hl, ha, huniq⟩ := halg P.graded hu X hX
  have hgraph : ∀ y, HasOrbitLabel P.graded (toralOrbit S X) y ↔ labelOrbit S l = y := by
    intro y
    refine hasOrbitLabel_iff.trans ⟨?_, fun hy => ⟨_, hl, hy⟩⟩
    rintro ⟨m, hm, rfl⟩
    rw [huniq _ hm]
  refine ⟨labelOrbit S l, ⟨l, rfl, ha⟩, ?_, ?_, hgraph⟩
  · intro τ m hm
    obtain ⟨σ, hσ, _⟩ := (hact B).2.1 τ
    obtain ⟨w, hw, rfl⟩ := labelOrbit_eq_iff.mp hm.symm
    have hXw : toralOrbit S (weylPoint w X) = toralOrbit S X :=
      (toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩).symm
    exact ((hgraph _).mp ⟨_, _, ho τ σ hσ _ hXw, rfl,
      (hl.weyl hw).change hsec hσ (ρ τ.gamma)⟩).symm
  · intro r
    rw [toralOrbit_inPiece_iff, labelOrbit_inPiece_iff]
    exact hl.inPiece_iff ha r

/-- An admissible flag has a lift fixed by every compatible pair of
lattice and field transformations that fixes the given flag. -/
def ToralLiftStatement : Prop :=
  ∀ {D : BasedDatum.{u,v,w}} {k : Type t} [Field k] [Finite k] {F : Type s} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)
    (H : Subgroup D.datum.Aut) [Finite H], D.datum.weylGroup ≤ H →
    IsUnit (Nat.card H : AlgebraicClosure k) →
    ∀ l : ToralLabel D (AlgebraicClosure k), ToralAdmissible l →
      ∃ X, HasToralLabel P.graded X l ∧
        ∀ (τ : TameOperator k) (σ : Gal(B.tameField/F)), τ.Realizes B σ →
          ∀ e ∈ H, changeLabel e.weightEquiv τ.onGrade l = l →
            changePoint e.weightEquiv (tameValues (B := B) σ) X = X

private theorem changeLabel_mul (a b c : D.X ≃ₗ[ℤ] D.X) (s : ℚ → K →ₗ[ℤ] K)
    (m : ToralLabel D K) :
    changeLabel (a * b * c) s m = weylLabel a (changeLabel b s (weylLabel c m)) := by
  simp only [changeLabel, weylLabel, List.map_map, Function.comp_def]
  rfl

private theorem exists_weyl_preimage {a : D.X ≃ₗ[ℤ] D.X} (ha : a ∈ leviWeyl D S) :
    ∃ e ∈ D.datum.weylGroup, e.weightEquiv = a := by
  have h := leviWeyl_le S ha
  rw [leviWeyl_univ] at h
  obtain ⟨e, rfl⟩ := h
  exact ⟨_, e.property, rfl⟩

/-- A lift preserving the stabilizer before taking the quotient suffices
for surjectivity on fixed orbits. -/
theorem LabelOrbit.Stable.lift (hz : z.Stable ρ) (ha : z.Admissible)
    (hlift : ToralLiftStatement.{u,v,w,s,t}) (P : TameGrading B)
    (H : Subgroup D.datum.Aut) [Finite H] (hw : D.datum.weylGroup ≤ H)
    (hu : IsUnit (Nat.card H : AlgebraicClosure k)) (hρ : ∀ γ, ρ γ ∈ H) :
    ∃ o, o.Regular ∧ o.Stable ρ B ∧ HasOrbitLabel P.graded o z ∧
      ∀ r, o.InPiece P.graded r ↔ z.InPiece r := by
  obtain ⟨l, rfl, had⟩ := ha
  obtain ⟨X, hl, hf⟩ := hlift P H hw hu l had
  refine ⟨toralOrbit S X, ⟨X, rfl, hl.1⟩, ?_, ⟨X, l, rfl, rfl, hl⟩, ?_⟩
  · intro τ σ hσ Y hY
    obtain ⟨a, ha, rfl⟩ := toralOrbit_eq_iff.mp hY.symm
    have hm : labelOrbit S (weylLabel a l) = labelOrbit S l :=
      (labelOrbit_eq_iff.mpr ⟨a, ha, rfl⟩).symm
    obtain ⟨b, hb, he⟩ := labelOrbit_eq_iff.mp (hz τ _ hm)
    obtain ⟨u, hu', rfl⟩ := exists_weyl_preimage ha
    obtain ⟨v, hv, rfl⟩ := exists_weyl_preimage hb
    refine toralOrbit_eq_iff.mpr ⟨v.weightEquiv, hb, ?_⟩
    have hh : v * ρ τ.gamma * u ∈ H :=
      H.mul_mem (H.mul_mem (hw hv) (hρ _)) (hw hu')
    have hmule : (v * ρ τ.gamma * u).weightEquiv =
        v.weightEquiv * (ρ τ.gamma).weightEquiv * u.weightEquiv := by
      change RootPairing.Equiv.weightHom D.datum (v * ρ τ.gamma * u) = _
      rw [map_mul, map_mul]
      rfl
    have hf' := hf τ σ hσ (v * ρ τ.gamma * u) hh
    rw [hmule, changeLabel_mul] at hf'
    exact hf' he
  · intro r
    rw [toralOrbit_inPiece_iff, labelOrbit_inPiece_iff]
    exact hl.inPiece_iff had r

end Langlands.Endoscopy.Weighted
