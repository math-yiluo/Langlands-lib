import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTwist
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadLiftTwistStatement
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductContragredient
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof

/-! # Real twists of a lift to a segment head -/

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

open Langlands.Classification

open CategoryTheory

private theorem product_eq_of {F : LocalFieldPackage.{0}} (T : F.TopologicalData)
    {n : ℕ} (B : GeneralLinear.BlockShape n) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ A : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F.Carrier),
      (T.normalizedProductInductionFunctor B).obj A =
        SmoothRep.of _ (T.isSmooth_normalizedProductInduced B (fun i => (A i).representation)) := by
  intro A
  rfl

private theorem product_twist_eq_of {F : LocalFieldPackage.{0}} (T : F.TopologicalData)
    {n : ℕ} (B : GeneralLinear.BlockShape n) (s : ℝ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ A : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F.Carrier),
      ((T.normalizedProductInductionFunctor B).obj fun i => (A i).twist
          (T.determinantPowerCharacter (B.size i) s)
          (T.isOpen_ker_determinantPowerCharacter (B.size i) s)) =
      SmoothRep.of _ (T.isSmooth_normalizedProductInduced B
        (fun i => Langlands.twist (T.determinantPowerCharacter (B.size i) s)
          (A i).representation)) := by
  intro A
  rfl

private theorem iso_of_raw {G : Type} [Group G] [TopologicalSpace G]
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W} (hρ : IsSmooth ρ) (hπ : IsSmooth π)
    (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G))
    (e : Nonempty ((Langlands.twist χ ρ).Equiv π)) :
    Nonempty (((SmoothRep.of _ hρ).twist χ hχ) ≅ SmoothRep.of _ hπ) :=
  e.map fun f => SmoothRep.mkIso f

private theorem smooth_twist_product {F : LocalFieldPackage.{0}} (T : F.TopologicalData)
    {n : ℕ} (B : GeneralLinear.BlockShape n) (s : ℝ) :
    letI := T.topology
    ∀ A : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F.Carrier),
      Nonempty ((((T.normalizedProductInductionFunctor B).obj A).twist
        (T.determinantPowerCharacter n s) (T.isOpen_ker_determinantPowerCharacter n s)) ≅
        ((T.normalizedProductInductionFunctor B).obj fun i => (A i).twist
          (T.determinantPowerCharacter (B.size i) s)
          (T.isOpen_ker_determinantPowerCharacter (B.size i) s))) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro A
  rw [product_twist_eq_of, product_eq_of]
  apply iso_of_raw
  exact Classification.CuspidalProductContragredient.nonempty_twist_productEquiv T B s
    (fun i => (A i).representation)

set_option maxHeartbeats 1200000 in
theorem IsSegmentHead.twist_equiv {F : LocalFieldPackage.{0}} {T : F.TopologicalData}
    {Δ : Segment.{0, 0} T} (s : ℝ) :
    letI := T.topology
    ∀ {π π' : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F.Carrier)},
      T.IsSegmentHead Δ π → T.IsSegmentHead (Δ.twist s) π' →
        Nonempty ((Langlands.twist (T.determinantPowerCharacter Δ.degree s) π.representation).Equiv
          π'.representation) := by
  let := T.topology
  rintro π π' ⟨A,hA,hπ⟩ ⟨A',hA',hπ'⟩
  let B := T.cuspidalShape (fun i : Fin Δ.length => Δ.member i)
    (n := Δ.degree) (by simp [Segment.member, Nat.mul_comm])
  let A₁ (i : Fin Δ.length) := GeneralLinear.SupercuspidalRep.twist
    (T.determinantPowerCharacter Δ.rank s) (T.isOpen_ker_determinantPowerCharacter Δ.rank s)
    (T.ker_determinant_le_ker_determinantPowerCharacter Δ.rank s) (T.segmentFactor Δ A i)
  have h₁ (i : Fin Δ.length) : ((Δ.twist s).member i).IsRepresentedBy (A₁ i) := by
    have e := congrArg (T.supercuspidalClassRealPowerTwist Δ.rank s)
      (T.segmentFactor_isRepresentedBy Δ hA i)
    change (A₁ i).isoClass = T.supercuspidalClassRealPowerTwist Δ.rank (i : ℝ)
      (T.supercuspidalClassRealPowerTwist Δ.rank s Δ.base.cls)
    refine e.trans ?_
    rw [supercuspidalClassRealPowerTwist_add, add_comm]
    exact T.supercuspidalClassRealPowerTwist_add Δ.rank s (i : ℝ) Δ.base.cls
  obtain ⟨iso⟩ := smooth_twist_product T B s (fun i => (T.segmentFactor Δ A i).obj)
  let e := SmoothRep.equivOfIso iso
  let e' := SmoothRep.equivOfIso (T.cuspidalProductInducedIsoOfRepresented
    (ρ := fun i : Fin Δ.length => (Δ.twist s).member i) (n := Δ.degree) (by simp [Segment.member, Nat.mul_comm])
    (A := A₁) (A' := T.segmentFactor (Δ.twist s) A') h₁
    (T.segmentFactor_isRepresentedBy _ hA'))
  have h := (isIrreducibleHead_twist_iff (T.determinantPowerCharacter Δ.degree s) _ _).mpr hπ
  have h' : IsIrreducibleHead (T.segmentInduced (Δ.twist s) A').representation
      (Langlands.twist (T.determinantPowerCharacter Δ.degree s) π.representation) :=
    h.of_equiv (e.trans e')
  obtain ⟨f⟩ := h'.nonempty_headEquiv
  obtain ⟨f'⟩ := hπ'.nonempty_headEquiv
  exact ⟨f.symm.trans f'⟩

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

namespace Langlands.KazhdanPatterson

theorem determinantNorm_eq_ofInstances (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) :
    JacquetLanglands.determinantNorm F r =
      (show (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData from
        LocalFieldData.ofInstances F).determinantNorm r := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply NNReal.eq
  change LocalField.residueNormalizedAbsoluteValue F (GeneralLinear.determinant g : F) =
    (LocalFieldData.ofInstances F).normalizedAbs (GeneralLinear.determinant g : F)
  rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F (GeneralLinear.determinant g).ne_zero]
  simp only [LocalFieldData.normalizedAbs, ite_eq_right (GeneralLinear.determinant g).ne_zero,
    LocalFieldData.ord, neg_neg]
  rfl

theorem kpSegmentHeadLiftTwist : KPSegmentHeadLiftTwistStatement := by
  intro F _ _ _ _ n _ hn H c T Δ K G D ε ρ π₀ hπ₀ h t π hπ
  obtain ⟨e⟩ := hπ₀.twist_equiv ((n : ℝ) * t) hπ
  have ht := h.realPowerTwist t
  rw [determinantNorm_eq_ofInstances] at ht
  exact ht.congr_right e

end Langlands.KazhdanPatterson
