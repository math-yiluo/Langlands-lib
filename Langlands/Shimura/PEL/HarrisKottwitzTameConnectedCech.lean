import Langlands.AbelianScheme.PolarizedFiniteLevel.CechComparisons
import Langlands.AbelianScheme.PolarizedAbelianSchemeEtaleDescentStatement
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.GroupScheme.Descent.ConnectedTestDatum
import Langlands.Shimura.PEL.HarrisKottwitzTameInvariantPolarization
import Langlands.Shimura.PEL.HarrisKottwitzTameIsoUniqueness

/-! # The connected Čech comparisons of an integral Harris class -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.Shimura.PEL

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {B S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {u : B ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {W : TameLevel D p}
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W)
    {q : S ⟶ B} (hq : q ≫ u = s)

omit [IsLocallyNoetherian S] [NumberField K] [IsTotallyComplex K] in
include hq in
private theorem structure_eq {T : Scheme.{0}} {a b : T ⟶ S} (hab : a ≫ q = b ≫ q) :
    b ≫ s = a ≫ s := by
  rw [← hq, ← Category.assoc, ← Category.assoc, hab]

/-- Two pullbacks of the class to a connected common test agree. -/
def WithAwayLevel.ConnectedOverlapCompatible : Prop :=
  ∀ (T : Scheme.{0}) [IsLocallyNoetherian T] [ConnectedSpace T]
    (a b : T ⟶ S) (hab : a ≫ q = b ≫ q),
    Nonempty (WithAwayLevel.Iso (x.pullbackOver a rfl)
      (x.pullbackOver b (structure_eq hq hab)))

namespace TameInvariantModel

variable {x} (M : TameInvariantModel x) (hcov : x.ConnectedOverlapCompatible hq)
    (hW : TameLevelSufficientlySmall D p W)

omit [IsLocallyNoetherian S] in
private theorem structure_comp {T R : Scheme.{0}} (f : R ⟶ T) {a b : T ⟶ S}
    (hab : a ≫ q = b ≫ q) : (f ≫ a) ≫ q = (f ≫ b) ≫ q := by
  simp only [Category.assoc, hab]

section Comparison

local notation "loc" B:arg => (CoefficientExtension.of B : PrimeToPCategory p _)

set_option allowUnsafeReducibility true in
attribute [local reducible] WithAwayLevel.pullbackOver TameInvariantModel.pullbackOver
  primeToPBaseChange CoefficientExtension.lift CoefficientExtension.inclusion

variable {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T]

private def retargetIso {a b : T ⟶ S}
    {t t' : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {ha : a ≫ s = t} {hb : b ≫ s = t} {ha' : a ≫ s = t'} {hb' : b ≫ s = t'}
    (h : t = t') (e : WithAwayLevel.Iso (x.pullbackOver a ha) (x.pullbackOver b hb)) :
    WithAwayLevel.Iso (x.pullbackOver a ha') (x.pullbackOver b hb') := by
  cases h
  exact e

omit [ConnectedSpace T] in
private theorem retargetIso_hom {a b : T ⟶ S}
    {t t' : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {ha : a ≫ s = t} {hb : b ≫ s = t} {ha' : a ≫ s = t'} {hb' : b ≫ s = t'}
    (h : t = t') (e : WithAwayLevel.Iso (x.pullbackOver a ha) (x.pullbackOver b hb)) :
    (retargetIso (ha' := ha') (hb' := hb') h e).tupleIso.iso.hom = e.tupleIso.iso.hom := by
  cases h
  rfl

/-- The unique small-level isomorphism on a connected overlap test. -/
def overlapIso (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    WithAwayLevel.Iso (x.pullbackOver a rfl) (x.pullbackOver b (structure_eq hq hab)) :=
  Classical.choice (hcov T a b hab)

/-- The prime-local homomorphism of the connected overlap comparison. -/
def overlapHom (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    HomP p ((baseChange a).obj x.tuple.abelian) ((baseChange b).obj x.tuple.abelian) :=
  (overlapIso hq hcov a b hab).tupleIso.iso.hom

/-- The overlap homomorphism intertwines the two pullbacks of the order action. -/
theorem overlapHom_intertwines (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) (r : Dat.order) :
    compP p _ _ _ (baseChangeHomP p a (x.tuple.action r).asHom) (overlapHom hq hcov a b hab) =
    compP p _ _ _ (overlapHom hq hcov a b hab) (baseChangeHomP p b (x.tuple.action r).asHom) :=
  (overlapIso hq hcov a b hab).tupleIso.intertwines r

/-- The actual comparison on a connected overlap test obtained by lattice reflection. -/
def actualOverlapIso (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    (baseChange a).obj M.abelian ≅ (baseChange b).obj M.abelian :=
  Classical.choose ((M.pullbackOver a rfl).exists_actual_compare
    (M.pullbackOver b (structure_eq hq hab)) (overlapIso hq hcov a b hab))

theorem actualOverlapIso_localization (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    homToHomP p (M.actualOverlapIso hq hcov a b hab).hom =
      (((M.pullbackOver a rfl).iso ≪≫ (overlapIso hq hcov a b hab).tupleIso.iso) ≪≫
        (M.pullbackOver b (structure_eq hq hab)).iso.symm).hom :=
  (Classical.choose_spec ((M.pullbackOver a rfl).exists_actual_compare
    (M.pullbackOver b (structure_eq hq hab)) (overlapIso hq hcov a b hab))).1

theorem actualOverlapIso_hom (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    compP p _ _ _ (homToHomP p (M.actualOverlapIso hq hcov a b hab).hom)
        (baseChangeHomP p b M.iso.hom) =
      compP p _ _ _ (baseChangeHomP p a M.iso.hom) (overlapHom hq hcov a b hab) := by
  let e := overlapIso hq hcov a b hab
  let Ma := M.pullbackOver a rfl
  let Mb := M.pullbackOver b (structure_eq hq hab)
  change homToHomP p (M.actualOverlapIso hq hcov a b hab).hom ≫ Mb.iso.hom =
    Ma.iso.hom ≫ e.tupleIso.iso.hom
  rw [M.actualOverlapIso_localization hq hcov a b hab,
    Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

include hW in
private theorem overlapIso_trans_hom (a b c : T ⟶ S) (hab : a ≫ q = b ≫ q)
    (hbc : b ≫ q = c ≫ q) :
    compP p _ _ _ (overlapHom hq hcov a b hab) (overlapHom hq hcov b c hbc) =
      overlapHom hq hcov a c (hab.trans hbc) := by
  let t₀ := a ≫ s
  let ha : a ≫ s = t₀ := rfl
  let hb : b ≫ s = t₀ := structure_eq hq hab
  let hc : c ≫ s = t₀ := structure_eq hq (hab.trans hbc)
  let e₁ : WithAwayLevel.Iso (x.pullbackOver a ha) (x.pullbackOver b hb) :=
    overlapIso hq hcov a b hab
  let e₂ : WithAwayLevel.Iso (x.pullbackOver b hb) (x.pullbackOver c hc) :=
    retargetIso hb (overlapIso hq hcov b c hbc)
  let e₃ : WithAwayLevel.Iso (x.pullbackOver a ha) (x.pullbackOver c hc) :=
    overlapIso hq hcov a c (hab.trans hbc)
  have he₂ : e₂.tupleIso.iso.hom = (overlapIso hq hcov b c hbc).tupleIso.iso.hom :=
    retargetIso_hom (ha' := hb) (hb' := hc) hb (overlapIso hq hcov b c hbc)
  have he := (e₁.trans e₂).hom_eq_of_small hW e₃
  change compP p _ _ _ e₁.tupleIso.iso.hom e₂.tupleIso.iso.hom = e₃.tupleIso.iso.hom at he
  rw [he₂] at he
  exact he

include hW in
/-- Composition of connected-test comparisons follows from small-level uniqueness. -/
theorem actualOverlapIso_trans (a b c : T ⟶ S) (hab : a ≫ q = b ≫ q)
    (hbc : b ≫ q = c ≫ q) :
    M.actualOverlapIso hq hcov a b hab ≪≫ M.actualOverlapIso hq hcov b c hbc =
      M.actualOverlapIso hq hcov a c (hab.trans hbc) := by
  apply CategoryTheory.Iso.ext
  apply Tate.homToHomP_injective (p := p)
  rw [CategoryTheory.Iso.trans_hom, ← compP_homToHomP]
  let Mc := M.pullbackOver c rfl
  apply (cancel_mono Mc.iso.hom).mp
  change compP p _ _ _ (compP p _ _ _
      (homToHomP p (M.actualOverlapIso hq hcov a b hab).hom)
      (homToHomP p (M.actualOverlapIso hq hcov b c hbc).hom)) (baseChangeHomP p c M.iso.hom) =
    compP p _ _ _ (homToHomP p (M.actualOverlapIso hq hcov a c (hab.trans hbc)).hom)
      (baseChangeHomP p c M.iso.hom)
  let Ma := (baseChange a).obj M.abelian
  let Mb := (baseChange b).obj M.abelian
  let Mc₀ := (baseChange c).obj M.abelian
  let Xa := (baseChange a).obj x.tuple.abelian
  let Xb := (baseChange b).obj x.tuple.abelian
  let Xc := (baseChange c).obj x.tuple.abelian
  let j₁ : loc Ma ⟶ loc Mb := homToHomP p (M.actualOverlapIso hq hcov a b hab).hom
  let j₂ : loc Mb ⟶ loc Mc₀ := homToHomP p (M.actualOverlapIso hq hcov b c hbc).hom
  let j₃ : loc Ma ⟶ loc Mc₀ := homToHomP p (M.actualOverlapIso hq hcov a c (hab.trans hbc)).hom
  let k₁ : loc Ma ⟶ loc Xa := baseChangeHomP p a M.iso.hom
  let k₂ : loc Mb ⟶ loc Xb := baseChangeHomP p b M.iso.hom
  let k₃ : loc Mc₀ ⟶ loc Xc := baseChangeHomP p c M.iso.hom
  let e₁ : loc Xa ⟶ loc Xb := overlapHom hq hcov a b hab
  let e₂ : loc Xb ⟶ loc Xc := overlapHom hq hcov b c hbc
  let e₃ : loc Xa ⟶ loc Xc := overlapHom hq hcov a c (hab.trans hbc)
  have h₁ : j₁ ≫ k₂ = k₁ ≫ e₁ := M.actualOverlapIso_hom hq hcov a b hab
  have h₂ : j₂ ≫ k₃ = k₂ ≫ e₂ := M.actualOverlapIso_hom hq hcov b c hbc
  have h₃ : j₃ ≫ k₃ = k₁ ≫ e₃ := M.actualOverlapIso_hom hq hcov a c (hab.trans hbc)
  have h₄ : e₁ ≫ e₂ = e₃ := overlapIso_trans_hom hq hcov hW a b c hab hbc
  change (j₁ ≫ j₂) ≫ k₃ = j₃ ≫ k₃
  rw [Category.assoc, h₂, ← Category.assoc j₁, h₁, Category.assoc, h₄, h₃]

include hW in
private theorem overlapIso_restrict_hom {R : Scheme.{0}} [IsLocallyNoetherian R] [ConnectedSpace R]
    (f : R ⟶ T) (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    overlapHom hq hcov (f ≫ a) (f ≫ b) (structure_comp f hab) =
      compP p _ _ _
        (compP p _ _ _ (homToHomP p (baseChangeCompIso a f x.tuple.abelian).hom)
          (baseChangeHomP p f (overlapHom hq hcov a b hab)))
        (homToHomP p (baseChangeCompIso b f x.tuple.abelian).inv) := by
  let e := overlapIso hq hcov a b hab
  let hb := structure_eq hq hab
  let w := (f ≫ a) ≫ s
  let hfw : f ≫ a ≫ s = w := (Category.assoc f a s).symm
  let ea := x.pullbackCompIso a f rfl hfw
  let eb := x.pullbackCompIso b f hb hfw
  let et := (ea.trans (e.pullbackOver f hfw)).trans eb.symm
  have he := (overlapIso hq hcov (f ≫ a) (f ≫ b) (structure_comp f hab)).hom_eq_of_small hW et
  change _ = _ at he
  exact he

private theorem restrict_comparison_of_squares
    {𝒞 : Type*} [Category 𝒞]
    {A₀ B₀ X₀ Y₀ A₁ B₁ X₁ Y₁ : 𝒞}
    (aM : A₀ ≅ A₁) (bM : B₀ ≅ B₁) (aX : X₀ ≅ X₁) (bX : Y₀ ≅ Y₁)
    {ka₀ : A₀ ⟶ X₀} {kb₀ : B₀ ⟶ Y₀} {ka₁ : A₁ ⟶ X₁} {kb₁ : B₁ ⟶ Y₁}
    {e₀ : X₀ ⟶ Y₀} {e₁ : X₁ ⟶ Y₁} {j₀ : A₀ ⟶ B₀} {j₁ : A₁ ⟶ B₁}
    (ha : ka₀ ≫ aX.hom = aM.hom ≫ ka₁) (hb : kb₀ ≫ bX.hom = bM.hom ≫ kb₁)
    (h₀ : j₀ ≫ kb₀ = ka₀ ≫ e₀) (h₁ : j₁ ≫ kb₁ = ka₁ ≫ e₁)
    (he : e₀ = (aX.hom ≫ e₁) ≫ bX.inv) :
    ((aM.hom ≫ j₁) ≫ bM.inv) ≫ bM.hom ≫ kb₁ = j₀ ≫ bM.hom ≫ kb₁ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h₁, ← Category.assoc aM.hom, ← ha, Category.assoc, ← hb,
    ← Category.assoc j₀, h₀, he]
  simp

private theorem iso_eq_of_map_of_cancel {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (L : 𝒞 ⥤ 𝒟) {A B A' B' : 𝒞} {Y : 𝒟}
    (a : A' ≅ A) (b : B' ≅ B) (j : A ≅ B) (j' : A' ≅ B')
    (k : L.obj B ≅ Y) (hinj : Function.Injective (L.map : (A' ⟶ B') → _))
    (h : ((L.map a.hom ≫ L.map j.hom) ≫ L.map b.inv) ≫ L.map b.hom ≫ k.hom =
      L.map j'.hom ≫ L.map b.hom ≫ k.hom) :
    (a ≪≫ j) ≪≫ b.symm = j' := by
  apply CategoryTheory.Iso.ext
  apply hinj
  apply (cancel_mono ((L.mapIso b) ≪≫ k).hom).mp
  simpa only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
    Functor.map_comp, Functor.mapIso_hom] using h

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2400000 in
include hW in
/-- Restriction of the actual comparisons uses the direct and successive base-change
isomorphisms. -/
theorem actualOverlapIso_restrict {R : Scheme.{0}} [IsLocallyNoetherian R] [ConnectedSpace R]
    (f : R ⟶ T) (a b : T ⟶ S) (hab : a ≫ q = b ≫ q) :
    ((baseChangeCompIso a f M.abelian ≪≫ (baseChange f).mapIso
      (M.actualOverlapIso hq hcov a b hab)) ≪≫ (baseChangeCompIso b f M.abelian).symm) =
        M.actualOverlapIso hq hcov (f ≫ a) (f ≫ b) (structure_comp f hab) := by
  let X := x.tuple.abelian
  let aM := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
    (baseChangeCompIso a f M.abelian)
  let bM := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
    (baseChangeCompIso b f M.abelian)
  let aX := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
    (baseChangeCompIso a f X)
  let bX := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
    (baseChangeCompIso b f X)
  let j := M.actualOverlapIso hq hcov a b hab
  let j' := M.actualOverlapIso hq hcov (f ≫ a) (f ≫ b) (structure_comp f hab)
  let F := primeToPBaseChange p f
  let k := M.iso.hom
  let Ma := (baseChange a).obj M.abelian
  let Mb := (baseChange b).obj M.abelian
  let Xa := (baseChange a).obj X
  let Xb := (baseChange b).obj X
  let Ma' := (baseChange (f ≫ a)).obj M.abelian
  let Mb' := (baseChange (f ≫ b)).obj M.abelian
  let Xa' := (baseChange (f ≫ a)).obj X
  let Xb' := (baseChange (f ≫ b)).obj X
  let e : loc Xa ⟶ loc Xb := overlapHom hq hcov a b hab
  let e' : loc Xa' ⟶ loc Xb' := overlapHom hq hcov (f ≫ a) (f ≫ b) (structure_comp f hab)
  let ka : loc Ma ⟶ loc Xa := baseChangeHomP p a k
  let kb : loc Mb ⟶ loc Xb := baseChangeHomP p b k
  let ka' : loc Ma' ⟶ loc Xa' := baseChangeHomP p (f ≫ a) k
  let kb' : loc Mb' ⟶ loc Xb' := baseChangeHomP p (f ≫ b) k
  let jP : loc Ma ⟶ loc Mb := homToHomP p j.hom
  let jP' : loc Ma' ⟶ loc Mb' := homToHomP p j'.hom
  have haq : ka' ≫ aX.hom = aM.hom ≫ F.map ka := by
    change compP p Ma' Xa' ((baseChange f).obj Xa) ka'
      (homToHomP p (baseChangeCompIso a f X).hom) =
        compP p Ma' ((baseChange f).obj Ma) ((baseChange f).obj Xa)
          (homToHomP p (baseChangeCompIso a f M.abelian).hom) (baseChangeHomP p f ka)
    dsimp only [Ma', Xa', Ma, Xa, ka', ka]
    exact baseChangeHomP_base_comp p (A := M.abelian) (B := X) a f k
  have hbq : kb' ≫ bX.hom = bM.hom ≫ F.map kb := by
    change compP p Mb' Xb' ((baseChange f).obj Xb) kb'
      (homToHomP p (baseChangeCompIso b f X).hom) =
        compP p Mb' ((baseChange f).obj Mb) ((baseChange f).obj Xb)
          (homToHomP p (baseChangeCompIso b f M.abelian).hom) (baseChangeHomP p f kb)
    dsimp only [Mb', Xb', Mb, Xb, kb', kb]
    exact baseChangeHomP_base_comp p (A := M.abelian) (B := X) b f k
  have habq : F.map jP ≫ F.map kb = F.map ka ≫ F.map e := by
    have h₀ := actualOverlapIso_hom (x := x) (q := q) hq M hcov a b hab
    have hh : jP ≫ kb = ka ≫ e := by
      change compP p Ma Mb Xb jP kb = compP p Ma Xa Xb ka e
      dsimp only [Ma, Mb, Xa, Xb, X, jP, kb, ka, j, k, e]
      with_reducible_and_instances exact h₀
    calc F.map jP ≫ F.map kb = F.map (jP ≫ kb) := (F.map_comp jP kb).symm
      _ = F.map (ka ≫ e) := congrArg (fun k : loc Ma ⟶ loc Xb => F.map k) hh
      _ = F.map ka ≫ F.map e := F.map_comp ka e
  have habq' : jP' ≫ kb' = ka' ≫ e' := by
    have h₀ := actualOverlapIso_hom (x := x) (q := q) hq M hcov (f ≫ a) (f ≫ b) (structure_comp f hab)
    change compP p Ma' Mb' Xb' jP' kb' = compP p Ma' Xa' Xb' ka' e'
    dsimp only [Ma', Mb', Xa', Xb', X, jP', kb', ka', j', k, e']
    with_reducible_and_instances exact h₀
  have he' : e' = (aX.hom ≫ F.map e) ≫ bX.inv := by
    have h₀ := overlapIso_restrict_hom (x := x) (q := q) hq hcov hW f a b hab
    change e' = compP p Xa' ((baseChange f).obj Xb) Xb'
      (compP p Xa' ((baseChange f).obj Xa) ((baseChange f).obj Xb)
        (homToHomP p (baseChangeCompIso a f X).hom) (baseChangeHomP p f e))
      (homToHomP p (baseChangeCompIso b f X).inv)
    dsimp only [Xa', Xb', Xa, Xb, X, e, e']
    with_reducible_and_instances exact h₀
  let kIso : F.obj (loc Mb) ≅ F.obj (loc Xb) :=
    F.mapIso ((primeToPBaseChange p b).mapIso M.iso)
  have hr := restrict_comparison_of_squares aM bM aX bX haq hbq habq' habq he'
  let a₀ : Ma' ≅ (baseChange f).obj Ma := baseChangeCompIso a f M.abelian
  let b₀ : Mb' ≅ (baseChange f).obj Mb := baseChangeCompIso b f M.abelian
  let j₀ : (baseChange f).obj Ma ≅ (baseChange f).obj Mb := (baseChange f).mapIso j
  let L : AbelianScheme R ⥤ PrimeToPCategory p R :=
    CoefficientExtension.inclusion (PrimeLocalIntegers p)
  refine iso_eq_of_map_of_cancel L a₀ b₀ j₀ j' kIso (Tate.homToHomP_injective p) ?_
  have hmap : L.map j₀.hom = F.map jP :=
    (baseChangeHomP_homToHomP p f j.hom).symm
  rw [hmap]
  dsimp only [L, a₀, b₀, aM, bM, jP', kIso, kb, Functor.mapIso_hom,
    Functor.mapIso_inv, homToHomP, primeToPBaseChange, baseChangeHomP,
    CoefficientExtension.inclusion, CoefficientExtension.lift] at hr ⊢
  with_reducible_and_instances exact hr

end Comparison

open Langlands.GroupScheme.Descent

/-- Assemble the actual overlap isomorphism and cocycle from the connected tests. -/
def connectedTestIsos : ConnectedTestIsos q M.abelian.toGrp where
  iso T _ _ a b hab := grpIso (M.actualOverlapIso hq hcov a b hab)
  restrict := by
    intro T R _ _ _ _ f a b hab
    let i := M.actualOverlapIso hq hcov a b hab
    let j := M.actualOverlapIso hq hcov (f ≫ a) (f ≫ b) (structure_comp f hab)
    have he := congrArg (fun e : (baseChange (f ≫ a)).obj M.abelian ≅
      (baseChange (f ≫ b)).obj M.abelian => AbelianScheme.groupHom e.hom)
      (M.actualOverlapIso_restrict hq hcov hW f a b hab)
    change pullIso f rfl rfl (grpIso i) = grpIso j
    apply CategoryTheory.Iso.ext
    simp only [pullIso, pullbackComparison, eqToIso_refl, Iso.trans_refl, ← Iso.trans_assoc,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom]
    exact he
  trans := by
    intro T _ _ a b c hab hbc
    exact congrArg (fun e : (baseChange a).obj M.abelian ≅ (baseChange c).obj M.abelian => grpIso e)
      (M.actualOverlapIso_trans hq hcov hW a b c hab hbc)

variable {M} (μ : M.RayPolarization) [Etale q]

include hW in
/-- The actual descent datum preserves the polarization chosen on the connected cover.
The two pullbacks have the same degree on every connected common test. -/
theorem polarizedEtaleDescentCompatible [ConnectedSpace S] :
    PolarizedEtaleDescentCompatible P (M.connectedTestIsos hq hcov hW).datum
      μ.dualWitness μ.hom := by
  let F := M.connectedTestIsos hq hcov hW
  let V := μ.dualWitness
  obtain ⟨d, hd, hμ⟩ := μ.exists_pos_hasDegreeSquare
  let 𝒰 := componentOpenCover (Overlap q)
  change DualWitness.transportMap P (ofGrpIso F.overlap) (V.pullback P (fst q))
      (V.pullback P (snd q)) (V.pullbackMap P (snd q) (V.pullback P (snd q)) μ.hom) =
    V.pullbackMap P (fst q) (V.pullback P (fst q)) μ.hom
  have : IsIso (Limits.Sigma.desc 𝒰.f) := componentCoproductDesc_isIso (Overlap q)
  apply V.transportMap_eq_of_disjointCover P (fst q) (snd q) F.overlap μ.hom 𝒰
  intro i
  let v := 𝒰.f i
  have : ConnectedSpace (𝒰.X i) := componentSchemeConnected (Overlap q) i
  let a := v ≫ fst q
  let b := v ≫ snd q
  have hab : a ≫ q = b ≫ q := by simp only [a, b, Category.assoc, Limits.pullback.condition]
  have hw := F.overlap_onTest v rfl rfl hab
  change pullIso v rfl rfl F.overlap = grpIso (M.actualOverlapIso hq hcov a b hab) at hw
  rw [hw]
  exact (μ.pullbackOver a rfl).transportMap_eq_of_hasDegreeSquare
    (μ.pullbackOver b (structure_eq hq hab)) (overlapIso hq hcov a b hab)
    (M.actualOverlapIso hq hcov a b hab) (M.actualOverlapIso_localization hq hcov a b hab)
    hd (μ.hasDegreeSquare_pullbackOver a rfl hμ)
    (μ.hasDegreeSquare_pullbackOver b (structure_eq hq hab) hμ)

#print axioms structure_eq
#print axioms structure_comp
#print axioms overlapHom_intertwines
#print axioms actualOverlapIso_localization
#print axioms retargetIso_hom
#print axioms actualOverlapIso_hom
#print axioms overlapIso_trans_hom
#print axioms actualOverlapIso_trans
#print axioms overlapIso_restrict_hom
#print axioms restrict_comparison_of_squares
#print axioms iso_eq_of_map_of_cancel
#print axioms actualOverlapIso_restrict
#print axioms connectedTestIsos
#print axioms polarizedEtaleDescentCompatible

end TameInvariantModel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
