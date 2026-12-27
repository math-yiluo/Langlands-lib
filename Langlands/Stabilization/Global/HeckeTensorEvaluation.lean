import Langlands.Stabilization.Global.HeckeWeightedTransfer
import Langlands.Representation.RestrictedTensor.Scalars

/-! # Evaluating auxiliary transfer tensors on the designated component -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry Filter
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.RestrictedTensor Langlands.FiniteTensor

namespace Langlands.Stabilization.Global.HeckeAuxiliaryRead

section
variable {Idx : Type} {V : Idx → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {M : Finset Idx} {u : ∀ i, V i} {P : Idx → Type*} {Y : Type*}
  (L : ∀ i, P i → Module.Dual ℂ (V i)) (y : Y → ∀ i, P i)
  (h : ∀ x, ∀ᶠ i in cofinite, L i (y x i) (u i) = 1)

/-- The scalar restricted tensor absorbs the reference values outside a finite set
that can depend on the point. -/
def tensorValues (M : Finset Idx) : Space ℂ V M u →ₗ[ℂ] (Y → ℂ) :=
  LinearMap.pi fun x => (scalarEvaluation ℂ M).comp
    (RestrictedTensor.map M M u (fun _ => 1) (fun i => L i (y x i)) (h x))

theorem tensorValues_pure (I : Index M) (v : ∀ i : I.val, V i) (x : Y)
    (hx : ∀ i ∉ I.val, L i (y x i) (u i) = 1) :
    tensorValues L y h M (RestrictedTensor.pure M u I v) x =
      ∏ i : I.val, L i (y x i) (v i) := by
  simp only [tensorValues, LinearMap.pi_apply, LinearMap.comp_apply,
    map_pure_of_preserves _ _ _ _ _ _ I I.property hx, scalarEvaluation_pure]

theorem tensorValues_injective
    (sep : ∀ i (v : V i), (∀ p, L i p v = 0) → v = 0)
    (realize : ∀ (I : Index M) (p : ∀ i : I.val, P i), ∃ x,
      (∀ i : I.val, y x i = p i) ∧ (∀ i ∉ I.val, L i (y x i) (u i) = 1)) :
    Function.Injective (tensorValues L y h M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨I, v, rfl⟩ := exists_of M u z
  suffices v = 0 by rw [this, map_zero]
  refine productFunctional_separates (fun i : I.val => L i) (fun i => sep i) v ?_
  intro p
  obtain ⟨x, hp, hx⟩ := realize I p
  have eq : (LinearMap.proj x).comp ((tensorValues L y h M).comp (of ℂ V M u I)) =
      productFunctional (fun i : I.val => L i (p i)) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro a
    change tensorValues L y h M (RestrictedTensor.pure M u I a) x =
      productFunctional (fun i : I.val => L i (p i)) (PiTensorProduct.tprod ℂ a)
    rw [tensorValues_pure L y h _ _ _ hx, productFunctional_tprod]
    exact Finset.prod_congr rfl fun i _ => by rw [hp i]
  rw [← eq, LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero]

end

variable {F : Type} [Field F] [NumberField F]
  {S : Setting F} {d : S.Datum} {R : Realization d}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T : TransferSetup R ζ}
  (E : TransferData T) {X : HeckeStage F} (e : X.G ≅ T.aux.group.G)

abbrev Argument (T : TransferSetup R ζ) : Block F → Type
  | none => ∀ w, (T.aux.localTarget (.inl w)).points
  | some p => (T.aux.localTarget (.inr p)).points

def coordinate (x : AdelicGroupPoints F X.G) : ∀ i, Argument T i
  | none => fun w => localize (T := T) (X := X) e x (.inl w)
  | some p => localize (T := T) (X := X) e x (.inr p)

def atBlock (T : TransferSetup R ζ) : ∀ i, Argument T i → Module.Dual ℂ (T.target.Local i)
  | none, a => { toFun := fun g => (g (fun _ => ())).val a
                 map_add' := fun _ _ => rfl
                 map_smul' := fun _ _ => rfl }
  | some p, a => (T.target (.inr p)).eval () a

theorem separates (i : Block F) (g : T.target.Local i)
    (h : ∀ a, atBlock T i a g = 0) : g = 0 := by
  cases i with
  | none =>
    funext j
    have hj : j = fun _ => () := Subsingleton.elim _ _
    rw [hj]
    exact Subtype.ext (funext h)
  | some p =>
    funext j
    have hj : j = () := Subsingleton.elim _ _
    rw [hj]
    exact Subtype.ext (funext h)

theorem unit_at (p : FinitePlace F) (hp : Sum.inr p ∉ E.exceptional)
    (k : (T.aux.localTarget (.inr p)).points)
    (hk : k ∈ T.aux.H.integral p (T.aux.localIndex (.inr p))) :
    atBlock T (some p) k (T.target.unit (some p)) = 1 := by
  apply (T.target.unit_spec (E.targetGood p hp).1 ()).1 k
  change k ∈ T.targetLevels.K _ _
  rw [show T.targetLevels.K (.inr p) (T.aux.localIndex (.inr p)) = _ from
    E.good.targetIntegral p hp _]
  exact hk

include E in
theorem unit_almost (x : AdelicGroupPoints F X.G) :
    ∀ᶠ i in cofinite, atBlock T i (coordinate (T := T) (X := X) e x i) (T.target.unit i) = 1 := by
  have ha : ∀ᶠ p : FinitePlace F in cofinite,
      localize (T := T) (X := X) e x (.inr p) ∈ T.aux.H.integral p (T.aux.localIndex (.inr p)) :=
    ((T.aux.H.identification T.aux.index).restricted (localize (T := T) (X := X) e x)).mp
      ⟨AdelicGroupPoints.map F _ _ e.hom x, fun _ => rfl⟩
  have hb := eventually_cofinite.mp ha
  refine eventually_cofinite.mpr ((E.indices ∪ hb.toFinset.image some).finite_toSet.subset ?_)
  intro i hi
  cases i with
  | none => exact Finset.mem_union_left _ (none_mem_blocks _)
  | some p =>
    by_cases he : Sum.inr p ∈ E.exceptional
    · exact Finset.mem_union_left _ ((some_mem_blocks _ _).mpr he)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p, hb.mem_toFinset.mpr (fun hk => hi (unit_at E p he _ hk)), rfl⟩)

theorem realize_blocks (I : Index E.indices) (a : ∀ i : I.val, Argument T i) :
    ∃ x, (∀ i : I.val, coordinate (T := T) (X := X) e x i = a i) ∧
      ∀ i ∉ I.val, atBlock T i (coordinate (T := T) (X := X) e x i) (T.target.unit i) = 1 := by
  have hn := I.property (none_mem_blocks E.exceptional)
  let y : ∀ v, (T.aux.localTarget v).points
    | .inl w => a ⟨none, hn⟩ w
    | .inr p => if h : some p ∈ I.val then a ⟨some p, h⟩ else 1
  have hr : ∀ᶠ p : FinitePlace F in cofinite,
      y (.inr p) ∈ T.aux.H.integral p (T.aux.localIndex (.inr p)) := by
    apply eventually_cofinite.mpr
    apply (I.val.finite_toSet.preimage (f := some) (Option.some_injective _).injOn).subset
    intro p hp
    change some p ∈ I.val
    by_contra he
    apply hp
    dsimp only [y]
    rw [dite_eq_right he]
    exact Subgroup.one_mem _
  obtain ⟨z, hz⟩ := ((T.aux.H.identification T.aux.index).restricted y).mpr hr
  let x := AdelicGroupPoints.map F _ _ e.inv z
  have hmap : AdelicGroupPoints.map F _ _ e.hom x = z := by
    unfold x
    rw [← Realization.QuasiSplitAuxiliary.Attached.Hom.adelic_comp, Iso.inv_hom_id]
    change z ≫ 𝟙 _ = z
    exact Category.comp_id _
  have hx (v : Place F) : localize (T := T) (X := X) e x v = y v := by
    unfold localize
    rw [hmap]
    exact hz v
  refine ⟨x, ?_, ?_⟩
  · rintro ⟨_ | p, hi⟩
    · exact funext fun w => hx (.inl w)
    · exact (hx (.inr p)).trans (dite_eq_left hi)
  · rintro (_ | p) hi
    · exact (hi hn).elim
    · refine unit_at E p (fun he => hi (I.property ((some_mem_blocks _ _).mpr he))) _ ?_
      change localize (T := T) (X := X) e x (.inr p) ∈ _
      rw [hx]
      dsimp only [y]
      rw [dite_eq_right hi]
      exact Subgroup.one_mem _

/-- Pointwise evaluation of the actual target restricted tensor. -/
def onComponent : E.stable.family.Test E.indices →ₗ[ℂ] (AdelicGroupPoints F X.G → ℂ) :=
  tensorValues (atBlock T) (coordinate (T := T) (X := X) e) (unit_almost E e) E.indices

theorem onComponent_injective : Function.Injective (onComponent E (X := X) e) :=
  tensorValues_injective (atBlock T) (coordinate (T := T) (X := X) e)
    (unit_almost E e) (fun i => separates i) (realize_blocks E e)

theorem onComponent_product (x : AdelicGroupPoints F X.G) :
    ∃ B : Finset (Block F), ∀ I : Index E.indices, B ⊆ I.val →
      ∀ g : ∀ i : I.val, E.stable.family.Local i,
        onComponent E (X := X) e (RestrictedTensor.pure E.indices E.stable.family.unit I g) x =
          ∏ i : I.val, value T (localize (T := T) (X := X) e x) i (g i) := by
  have h := eventually_cofinite.mp (unit_almost E e x)
  refine ⟨h.toFinset, ?_⟩
  intro I hI g
  have hx : ∀ i ∉ I.val, atBlock T i (coordinate (T := T) (X := X) e x i)
      (T.target.unit i) = 1 :=
    fun i hi => by_contra fun hn => hi (hI (h.mem_toFinset.mpr hn))
  refine (tensorValues_pure (atBlock T) _ (unit_almost E e) I g x hx).trans ?_
  refine Finset.prod_congr rfl ?_
  rintro ⟨_ | p, hi⟩ _ <;> rfl

section
variable {Idx : Type} (A : OrbitalFamily.{0,0,0} Idx) {M : Finset Idx}
  {U : Type*} [AddCommGroup U] [Module ℂ U] (L : A.Test M →ₗ[ℂ] U)

/-- Compare the factors separately on pure tensors of the same stage. -/
def RespectsFactors : Prop :=
  ∀ (I : Index M) (g h : ∀ i : I.val, A.Local i),
    (∀ (i : I.val) j, (A.atPlace i).orbital j (g i) = (A.atPlace i).orbital j (h i)) →
    L (RestrictedTensor.pure M A.unit I g) = L (RestrictedTensor.pure M A.unit I h)

theorem respects_iff : RespectsFactors A L ↔ ∀ g h, A.Equivalent g h → L g = L h := by
  constructor
  · rintro hf _ _ ⟨I, g, h, rfl, rfl, he⟩
    choose s hs using fun i : I.val =>
      (A.atPlace i).classOf.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (A.atPlace i).kernel.mkQ_surjective)
    let q := PiTensorProduct.map s
    let f := L.comp (A.includeAt I)
    have factor : f = (f.comp q).comp (A.classAt I.val) := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro v
      change f (PiTensorProduct.tprod ℂ v) =
        f (q (A.classAt I.val (PiTensorProduct.tprod ℂ v)))
      unfold q
      rw [OrbitalFamily.classAt, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      apply hf I
      intro i
      apply ((A.atPlace i).classOf_eq_iff _ _).mp
      exact (LinearMap.congr_fun (hs i) _).symm
    change f g = f h
    rw [factor]
    simp only [LinearMap.comp_apply, (A.classAt_eq_iff _ _ _).mpr he]
  · intro hf I g h he
    apply hf
    refine ⟨I, PiTensorProduct.tprod ℂ g, PiTensorProduct.tprod ℂ h, rfl, rfl, ?_⟩
    intro j
    rw [OrbitalFamily.orbitalAt, productFunctional_tprod, productFunctional_tprod]
    exact Finset.prod_congr rfl fun i _ => he i (j i)

theorem range_pure :
    LinearMap.range L = Submodule.span ℂ {x | ∃ (I : Index M) (g : ∀ i : I.val, A.Local i),
      L (RestrictedTensor.pure M A.unit I g) = x} := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    induction y using RestrictedTensor.induction with
    | hpure I g => exact Submodule.subset_span ⟨I, g, rfl⟩
    | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | hsmul a x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨I, g, rfl⟩
    exact ⟨_, rfl⟩

end

/-- Analytic membership and generation expressed on the elementary products. -/
def Spans : Prop :=
  Submodule.span ℂ {f | ∃ (I : Index E.indices) (g : ∀ i : I.val, E.stable.family.Local i),
    onComponent E (X := X) e (RestrictedTensor.pure E.indices E.stable.family.unit I g) = f} =
    X.D.space

theorem range_eq (h : Spans E (X := X) e) :
    LinearMap.range (onComponent E (X := X) e) = X.D.space :=
  (range_pure E.stable.family (onComponent E e)).trans h

def inSpace (h : Spans E (X := X) e) :
    E.stable.family.Test E.indices ≃ₗ[ℂ] X.D.space :=
  LinearEquiv.ofInjective (onComponent E e) (onComponent_injective E e) ≪≫ₗ
    LinearEquiv.ofEq _ _ (range_eq E e h)

theorem inSpace_apply (h : Spans E (X := X) e) (g : E.stable.family.Test E.indices) :
    (inSpace E e h g).val = onComponent E e g := rfl

def toChart (h : Spans E (X := X) e)
    (hs : RespectsFactors E.stable.family (X.stable.comp (inSpace E e h).toLinearMap)) :
    Chart E X where
  iso := e
  read := (inSpace E e h).toLinearMap
  surjective := (inSpace E e h).surjective
  stable := (respects_iff _ _).mp hs
  product := onComponent_product E e

variable {E}
theorem Chart.read_val (C : Chart E X) (g : E.stable.family.Test E.indices) :
    (C.read g).val = onComponent E (X := X) C.iso g := by
  funext x
  let p : (AdelicGroupPoints F X.G → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj x
  suffices (p.comp X.D.space.subtype).comp C.read = p.comp (onComponent E C.iso) from
    LinearMap.congr_fun this g
  obtain ⟨B, hB⟩ := C.product x
  obtain ⟨D, hD⟩ := onComponent_product E C.iso x
  refine hom_ext_cofinal (B ∪ D) ?_
  intro I hI v
  obtain ⟨hb, hd⟩ := Finset.union_subset_iff.mp hI
  exact (hB I hb v).trans (hD I hd v).symm

theorem Chart.read_injective (C : Chart E X) : Function.Injective C.read := by
  intro g h he
  apply onComponent_injective E C.iso
  rw [← C.read_val, ← C.read_val, he]

theorem Chart.spans (C : Chart E X) : Spans E (X := X) C.iso := by
  unfold Spans
  rw [← range_pure E.stable.family (onComponent E C.iso)]
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    rw [← C.read_val]
    exact (C.read g).property
  · intro f hf
    obtain ⟨g, hg⟩ := C.surjective ⟨f, hf⟩
    exact ⟨g, (C.read_val g).symm.trans (congrArg Subtype.val hg)⟩

theorem Chart.respects (C : Chart E X) :
    RespectsFactors E.stable.family (X.stable.comp (inSpace E C.iso C.spans).toLinearMap) := by
  have hr : (inSpace E C.iso C.spans).toLinearMap = C.read := by
    exact LinearMap.ext fun g => Subtype.ext (C.read_val g).symm
  rw [hr]
  exact (respects_iff _ _).mpr C.stable

end Langlands.Stabilization.Global.HeckeAuxiliaryRead

namespace Langlands.Stabilization.Global
open HeckeAuxiliaryRead

/-- Evaluation is faithful and the chart conditions reduce to pure tensors. -/
def HeckeTensorEvaluationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum} {R : Realization d}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T : TransferSetup R ζ}
    (E : TransferData T) (X : HeckeStage F) (e : X.G ≅ T.aux.group.G),
    Function.Injective (onComponent E (X := X) e) ∧
    ((∃ C : Chart E X, C.iso = e) ↔ ∃ h : Spans E (X := X) e,
      RespectsFactors E.stable.family (X.stable.comp (inSpace E e h).toLinearMap)) ∧
    ∀ C : Chart E X, Function.Bijective C.read ∧
      ∀ g, (C.read g).val = onComponent E (X := X) C.iso g

end Langlands.Stabilization.Global
