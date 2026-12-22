import Langlands.Endoscopy.Global.InfinityTransfer

/-! # Compensated translations by corresponding central elements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

section
universe w u v
variable {I : Type w} {A B C D : OrbitalFamily.{w,u,v} I}
  {M : MatchingFamily A B} {N : MatchingFamily C D} {E E' : Finset I}

/-- A map that takes matches to matches preserves the stable kernel. -/
theorem MatchingFamily.Inputs.stableDescends (H : M.Inputs E) (K : N.Inputs E')
    (i : I) (U : A.Local i →ₗ[ℂ] C.Local i) (W : B.Local i →ₗ[ℂ] D.Local i)
    (h : ∀ f g, M.MatchesLocal i f g → N.MatchesLocal i (U f) (W g)) :
    (B.atPlace i).kernel ≤ LinearMap.ker ((D.atPlace i).classOf.comp W) := by
  intro g hg
  have hz : (B.atPlace i).classOf g = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hg
  have e : M.MatchesLocal i 0 g := by rw [H.matchesLocal_iff, hz, map_zero, map_zero]
  have t := (K.matchesLocal_iff i _ _).mp (h 0 g e)
  rw [map_zero, map_zero, map_zero] at t
  exact t
end

variable {F : Type} [Field F] [NumberField F]

/-- Left translation by a level element fixes the central extension of the unit. -/
theorem LocalTestData.unit_left {v : Place F} (A : LocalTestData v) {f : A.Test}
    (h : A.IsUnitTest f) (j : A.I) (a : (A.C j).points) (ha : a ∈ A.K j)
    (x : (A.C j).points) : A.eval j (a * x) f = A.eval j x f := by
  by_cases hx : ∃ z, A.embed j z * x ∈ A.K j
  · obtain ⟨z, hz⟩ := hx
    have hz' : A.embed j z * (a * x) ∈ A.K j := by
      rw [← mul_assoc, (A.central j z a).eq, mul_assoc]
      exact (A.K j).mul_mem ha hz
    have e := ((h j).1 _ hz').trans ((h j).1 _ hz).symm
    rw [A.eval_central, A.eval_central] at e
    exact mul_left_cancel₀ (Units.ne_zero _) e
  · have hx' : ¬∃ z, A.embed j z * (a * x) ∈ A.K j := by
      rintro ⟨z, hz⟩
      rw [← mul_assoc, (A.central j z a).eq, mul_assoc] at hz
      exact hx ⟨z, (Subgroup.mul_mem_cancel_left _ ha).mp hz⟩
    exact (not_ne_iff.mp (mt ((h j).2 _) hx')).trans (not_ne_iff.mp (mt ((h j).2 _) hx)).symm

namespace PlaceTests

variable (A : PlaceTests F)

/-- Local operators on the actual tests, specified by evaluation. At infinity the
translation is simultaneous in all variables, on the entire joint test space. -/
structure Translation (a : ∀ v j, ((A v).C j).points) (c : ∀ _ : Place F, ℂˣ) where
  op : ∀ i, A.Local i →ₗ[ℂ] A.Local i
  finite : ∀ (p : FinitePlace F) (f : (A (.inr p)).Test) j x,
    (A (.inr p)).eval j x (op (some p) f) =
      (c (.inr p)).val * (A (.inr p)).eval j (a (.inr p) j * x) f
  joint : ∀ (f : A.infinite.Test) j (x : A.infinite.Points j),
    ((op none f) j).val x = (∏ w, (c (.inl w)).val) *
      (f j).val (fun w => a (.inl w) (j w) * x w)
  integral : ∃ E : Finset (Place F), ∀ p, Sum.inr p ∉ E →
    c (.inr p) = 1 ∧ ∀ j, a (.inr p) j ∈ (A (.inr p)).K j

variable {A} {a : ∀ v j, ((A v).C j).points} {c : ∀ _ : Place F, ℂˣ}

theorem Translation.units (L : A.Translation a c) :
    ∀ᶠ i in Filter.cofinite, L.op i (A.unit i) = A.unit i := by
  obtain ⟨E, hE⟩ := L.integral
  apply Filter.eventually_cofinite.mpr
  apply (blocks E).finite_toSet.subset
  rintro (_ | p) h
  · exact none_mem_blocks E
  by_contra hp
  obtain ⟨hc, ha⟩ := hE p (mt (some_mem_blocks E p).mpr hp)
  apply h
  by_cases hg : A.Good p
  · funext j
    apply Subtype.ext
    funext x
    change (A (.inr p)).eval j x (L.op (some p) (A.unit (some p))) =
      (A (.inr p)).eval j x (A.unit (some p))
    rw [L.finite, hc, Units.val_one, one_mul]
    exact (A (.inr p)).unit_left (A.unit_spec hg) j _ (ha j) x
  · rw [unit, dite_eq_right hg, map_zero]

end PlaceTests

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G} {R : Realization d}
  {ζ : Z.Character} {T : TransferSetup R ζ}

/-- A subgroup of the auxiliary centre with corresponding elements on every source
component. Correspondence uses an admissible torus without a regularity condition. -/
structure TransferSetup.CentralComparison (T : TransferSetup R ζ) (v : Place F) where
  A : Subgroup (T.aux.localTarget v).points
  central : A ≤ Subgroup.center _
  source : ∀ j, A →* (S.localComponent v j).points
  sourceCentral : ∀ j a, source j a ∈ Subgroup.center _
  compatible : ∀ a : A, ∃ (e : R.AdmissibleTorus v) (t : rationalPoints e.source.torus.toGrp),
    rationalPoints.map e.source.inclusion t = T.aux.localProjectionPoints v a ∧
    ∀ j, S.StablyMatches v (e.point t) j (source j a)
  character : A →* ℂˣ
  restricts : ∀ (a : A) (z : T.central.torus.LocalPoints v), a.val = (T.target v).embed () z →
    character a = T.central.extendedCharacter.localCharacter v z

/-- On the prescribed central subgroup the multiplier cancels the auxiliary character. -/
theorem TransferSetup.CentralComparison.cancel {v : Place F} (C : T.CentralComparison v)
    (a : C.A) (z : T.central.torus.LocalPoints v) (h : a.val = (T.target v).embed () z)
    (f : (T.target v).Test) (x : (T.aux.localTarget v).points) :
    (C.character a).val * (T.target v).eval () (a.val * x) f =
      ((T.projectedCharacter v z)⁻¹ : ℂˣ).val * (T.target v).eval () x f := by
  rw [C.restricts a z h, h, T.target_eval, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

namespace TransferData

variable (D : TransferData T) (C : ∀ v, T.CentralComparison v) (a : ∀ v, (C v).A)

/-- The local central translation theorem, expressed on ordinary and stable
orbital integrals with the classical discriminants. -/
structure CentralTranslations where
  source : T.source.Translation (fun v j => (C v).source j (a v)) (fun _ => 1)
  target : T.target.Translation (fun v _ => (a v).val) (fun v => (C v).character (a v))
  descends : ∀ i, (D.ordinary.family.atPlace i).kernel ≤
    LinearMap.ker ((D.ordinary.family.atPlace i).classOf.comp (source.op i))
  finite : ∀ (p : FinitePlace F) f g, D.matrix.LocalMatch (.inr p) f g →
    D.matrix.LocalMatch (.inr p) (source.op (some p) f) (target.op (some p) g)
  joint : ∀ f g, D.matrix.JointMatch f g → D.matrix.JointMatch (source.op none f) (target.op none g)

namespace CentralTranslations

variable {D C a} (L : D.CentralTranslations C a) (H : D.Hypotheses)

def ordinary : D.SourceOp := ⟨L.source.op, L.descends, L.source.units⟩

def stable : D.TargetOp where
  op := L.target.op
  units := L.target.units
  descends i := by
    apply (D.inputs H).stableDescends (D.inputs H) i (L.source.op i)
    cases i with
    | some p =>
      intro f g h
      exact (D.matrix.finiteMatch_iff p _ _).mp
        (L.finite p f g ((D.matrix.finiteMatch_iff p f g).mpr h))
    | none =>
      intro f g h
      exact (D.matrix.jointMatch_iff _ _).mp
        (L.joint f g ((D.matrix.jointMatch_iff f g).mpr h))

theorem comparison : D.LocalCompatibility L.ordinary (L.stable H) := ⟨L.finite, L.joint⟩

variable {V : Finset (Place F)}

theorem atPlaces {f : T.source.At V} {g : T.target.At V} (e : IsTransferAt D V f g) :
    IsTransferAt D V (L.ordinary.finite (blocks V) f) ((L.stable H).finite (blocks V) g) :=
  (L.comparison H).atPlaces H e

theorem adelic {f : T.source.Test D.exceptional} {g : T.target.Test D.exceptional}
    (e : IsTransfer D f g) :
    IsTransfer D (L.ordinary.adelic D.indices D.indices f)
      ((L.stable H).adelic D.indices D.indices g) :=
  (L.comparison H).adelic H e

theorem transposeAt (s : D.stable.family.AtQ (blocks V) →ₗ[ℂ] ℂ)
    (x : D.ordinary.family.AtQ (blocks V)) :
    D.pullbackAt H V s (L.ordinary.finiteQ (blocks V) x) =
      s ((L.stable H).finiteQ (blocks V) (D.transferAt H V x)) :=
  (L.comparison H).transposeAt H s x

theorem transpose (s : D.stable.family.Q D.indices →ₗ[ℂ] ℂ) (x : D.ordinary.family.Q D.indices) :
    D.pullback H s (L.ordinary.adelicQ D.indices D.indices x) =
      s ((L.stable H).adelicQ D.indices D.indices (D.transfer H x)) :=
  (L.comparison H).transpose H s x

end CentralTranslations
end TransferData
end Langlands.Endoscopy.Global
