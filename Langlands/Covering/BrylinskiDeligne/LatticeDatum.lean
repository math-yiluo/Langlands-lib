import Langlands.Covering.BrylinskiDeligne.QuadraticForm
import Langlands.Covering.BrylinskiDeligne.RigidifiedCorootLift
import Langlands.GroupTheory.ExtensionPullback
import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Brylinski–Deligne lattice data and bisector data

For a split pinning with cocharacter lattice `Y` and coroot lattice `Y_sc`, a lattice datum for a
Weyl-invariant quadratic form `Q` is a central extension of `Y` by the units whose commutator
is the sign of the polarization `B_Q`, together with an equivalence between the rigidified
extension of `Y_sc` and the pullback of the extension to `Y_sc`. A bisector datum is a bisector
of `Q` together with a homomorphism from `Y_sc` to the units. The incarnation sends a bisector
datum to the lattice datum on the sign-cocycle extension of the bisector, whose comparison sends
the distinguished lift of a simple coroot to the point with that coroot and the value of the
homomorphism. -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.GroupTheory

variable {A E E' B D : Type*} [Group A] [Group E] [Group E'] [Group B] [Group D]

/-- An equivalence of extensions induces an equivalence of their pullbacks along the same
homomorphism, by `(e, d) ↦ (φ e, d)`. -/
def pullbackExtensionCongr {S : GroupExtension A E B} {S' : GroupExtension A E' B}
    (φ : S.Equiv S') (f : D →* B) :
    (pullbackExtension S f).Equiv (pullbackExtension S' f) :=
  GroupExtension.Equiv.ofMonoidHom
    (pullbackLift S'.rightHom f ((φ : E ≃* E').toMonoidHom.comp (pullbackFst S.rightHom f))
      (pullbackSnd S.rightHom f) (MonoidHom.ext fun z => by
        change S'.rightHom (φ z.1.1) = f z.1.2
        rw [φ.rightHom_map]
        exact z.property))
    (pullback_hom_ext (MonoidHom.ext fun a => φ.map_inl a) (MonoidHom.ext fun _ => rfl))
    (MonoidHom.ext fun _ => rfl)

@[simp] theorem pullbackExtensionCongr_apply_coe {S : GroupExtension A E B}
    {S' : GroupExtension A E' B} (φ : S.Equiv S') (f : D →* B)
    (z : Pullback S.rightHom f) :
    (pullbackExtensionCongr φ f z : E' × D) = (φ z.1.1, z.1.2) :=
  rfl

end Langlands.GroupTheory

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (p : SplitPinning G)

/-- The inclusion `Y_sc → Y` of the coroot lattice into the cocharacter lattice, as a
homomorphism of multiplicative groups. -/
def corootLatticeHom :
    Multiplicative (CorootLattice p) →* Multiplicative (cocharacterLattice p.torus) :=
  AddMonoidHom.toMultiplicative (corootLatticeInclusion p).toAddMonoidHom

@[simp] theorem corootLatticeHom_apply (y : Multiplicative (CorootLattice p)) :
    corootLatticeHom p y = Multiplicative.ofAdd (corootLatticeInclusion p y.toAdd) :=
  rfl

section Polarization

variable (Q : QuadraticForm ℤ (cocharacterLattice p.torus))

/-- The restriction of the polarization `B_Q` to the coroot lattice, which is the polarization of
the restricted quadratic form `Q_sc`. -/
def corootPolarization : LinearMap.BilinForm ℤ (CorootLattice p) :=
  (polarization Q).compl₁₂ (corootLatticeInclusion p) (corootLatticeInclusion p)

@[simp] theorem corootPolarization_apply (x y : CorootLattice p) :
    corootPolarization p Q x y =
      polarization Q (corootLatticeInclusion p x) (corootLatticeInclusion p y) :=
  rfl

theorem corootPolarization_isSymm : (corootPolarization p Q).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun _ _ => polarization_comm Q _ _

theorem corootPolarization_even (i : p.base.support) :
    Even (corootPolarization p Q (simpleCorootBasis p i) (simpleCorootBasis p i)) := by
  rw [corootPolarization_apply, polarization_self]
  exact even_two_mul _

/-- The rigidified extension `E_{Q_sc}` of the coroot lattice by the units for the restriction of
`Q`, with its distinguished simple-coroot lifts `simpleCorootLift`. -/
abbrev SimplyConnectedLatticeExtension : Type u :=
  RigidifiedCorootExtension p (corootPolarization p Q)

/-- The short exact sequence `Fˣ → E_{Q_sc} → Y_sc`. -/
abbrev simplyConnectedGroupExtension :
    GroupExtension Fˣ (SimplyConnectedLatticeExtension p Q) (Multiplicative (CorootLattice p)) :=
  rigidifiedCorootGroupExtension p (corootPolarization p Q)

end Polarization

/-- A Brylinski–Deligne lattice datum on the group `E` for the Weyl-invariant quadratic form `Q`:
an extension of the cocharacter lattice `Y` by `Fˣ` whose commutator of `x` and `y` is
`(-1) ^ B_Q(x̄, ȳ)` for the images `x̄, ȳ` in `Y`, and an equivalence of extensions of the coroot
lattice from `E_{Q_sc}` to the pullback of the extension along `Y_sc → Y`. -/
structure LatticeDatum (Q : WeylInvariantQuadraticForm p) (E : Type v) [Group E] where
  /-- The extension `Fˣ → E → Y`. -/
  extension : GroupExtension Fˣ E (Multiplicative (cocharacterLattice p.torus))
  /-- The commutator is the sign of the polarization on the projections. -/
  commutator : ∀ x y : E, ⁅x, y⁆ = extension.inl ((-1 : Fˣ) ^
    polarization Q.form (extension.rightHom x).toAdd (extension.rightHom y).toAdd)
  /-- The comparison `E_{Q_sc} ≅ q^* E` over the coroot lattice. -/
  comparison : (simplyConnectedGroupExtension p Q.form).Equiv
    (pullbackExtension extension (corootLatticeHom p))

namespace LatticeDatum

variable {p} {Q : WeylInvariantQuadraticForm p}

/-- The coefficients of a lattice datum are central. -/
theorem central {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E) :
    𝔈.extension.inl.range ≤ Subgroup.center E := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  have h := 𝔈.commutator (𝔈.extension.inl a) y
  rw [GroupExtension.rightHom_inl, toAdd_one, map_zero, LinearMap.zero_apply, zpow_zero,
    map_one, commutatorElement_eq_one_iff_mul_comm] at h
  exact h.symm

/-- An isomorphism of lattice data with the same quadratic form: an equivalence of the
extensions of `Y` whose pullback to the coroot lattice carries one comparison to the other. -/
structure Iso {E : Type v} {E' : Type w} [Group E] [Group E'] (𝔈 : LatticeDatum p Q E)
    (𝔈' : LatticeDatum p Q E') where
  /-- The equivalence of extensions of `Y` by `Fˣ`. -/
  equiv : 𝔈.extension.Equiv 𝔈'.extension
  /-- Compatibility with the comparisons on the coroot lattice. -/
  comparison_comm : ∀ x, pullbackExtensionCongr equiv (corootLatticeHom p) (𝔈.comparison x) =
    𝔈'.comparison x

namespace Iso

/-- Isomorphisms of lattice data with the same underlying map are equal. -/
@[ext] theorem ext {E : Type v} {E' : Type w} [Group E] [Group E'] {𝔈 : LatticeDatum p Q E}
    {𝔈' : LatticeDatum p Q E'} {φ ψ : Iso 𝔈 𝔈'} (h : ∀ x, φ.equiv x = ψ.equiv x) : φ = ψ := by
  obtain ⟨φ, _⟩ := φ
  obtain ⟨ψ, _⟩ := ψ
  congr 1
  exact DFunLike.ext _ _ h

/-- The identity isomorphism of a lattice datum. -/
def refl {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E) : Iso 𝔈 𝔈 where
  equiv := GroupExtension.Equiv.refl 𝔈.extension
  comparison_comm _ := Subtype.ext rfl

/-- The inverse of an isomorphism of lattice data. -/
def symm {E : Type v} {E' : Type w} [Group E] [Group E'] {𝔈 : LatticeDatum p Q E}
    {𝔈' : LatticeDatum p Q E'} (φ : Iso 𝔈 𝔈') : Iso 𝔈' 𝔈 where
  equiv := φ.equiv.symm
  comparison_comm x := by
    rw [← φ.comparison_comm x]
    apply Subtype.ext
    change ((φ.equiv : E ≃* E').symm (φ.equiv (𝔈.comparison x).1.1), (𝔈.comparison x).1.2) =
      (𝔈.comparison x).1
    rw [← GroupExtension.Equiv.coe_toMulEquiv, MulEquiv.symm_apply_apply]

/-- The composite of isomorphisms of lattice data. -/
def trans {E : Type v} {E' : Type w} {E'' : Type*} [Group E] [Group E'] [Group E'']
    {𝔈 : LatticeDatum p Q E} {𝔈' : LatticeDatum p Q E'} {𝔈'' : LatticeDatum p Q E''}
    (φ : Iso 𝔈 𝔈') (ψ : Iso 𝔈' 𝔈'') : Iso 𝔈 𝔈'' where
  equiv := φ.equiv.trans ψ.equiv
  comparison_comm x := by
    rw [← ψ.comparison_comm x, ← φ.comparison_comm x]
    exact Subtype.ext rfl

@[simp] theorem refl_equiv_apply {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E) (x : E) :
    (refl 𝔈).equiv x = x :=
  rfl

@[simp] theorem trans_equiv_apply {E : Type v} {E' : Type w} {E'' : Type*} [Group E] [Group E']
    [Group E''] {𝔈 : LatticeDatum p Q E} {𝔈' : LatticeDatum p Q E'}
    {𝔈'' : LatticeDatum p Q E''} (φ : Iso 𝔈 𝔈') (ψ : Iso 𝔈' 𝔈'') (x : E) :
    (φ.trans ψ).equiv x = ψ.equiv (φ.equiv x) :=
  rfl

end Iso

end LatticeDatum

/-- A bisector datum for `Q`: a bisector `D` of `Q` and a homomorphism `η` from the coroot
lattice to the units. -/
structure BisectorDatum (Q : WeylInvariantQuadraticForm p) where
  /-- The bisector `D`, an integral bilinear form with `D(y, y) = Q(y)`. -/
  bisector : Bisector Q.form
  /-- The homomorphism `η : Y_sc → Fˣ`. -/
  eta : Multiplicative (CorootLattice p) →* Fˣ

namespace BisectorDatum

variable {p} {Q : WeylInvariantQuadraticForm p}

/-- A morphism of bisector data `(D₁, η₁) → (D₂, η₂)`: a function `ξ : Y → Fˣ` with
`ξ(y₁ + y₂) ξ(y₁)⁻¹ ξ(y₂)⁻¹ = (-1) ^ (D₁(y₁, y₂) - D₂(y₁, y₂))` and
`ξ(α^∨) = η₂(α^∨) / η₁(α^∨)` for every simple coroot `α^∨`. -/
@[ext] structure Hom (δ₁ δ₂ : BisectorDatum p Q) where
  /-- The function `ξ` on the cocharacter lattice. -/
  toFun : cocharacterLattice p.torus → Fˣ
  /-- The defect of additivity is the sign of the difference of the bisectors. -/
  map_add : ∀ y₁ y₂, toFun (y₁ + y₂) * (toFun y₁)⁻¹ * (toFun y₂)⁻¹ =
    (-1 : Fˣ) ^ (δ₁.bisector.form y₁ y₂ - δ₂.bisector.form y₁ y₂)
  /-- The value at a simple coroot is the quotient of the two homomorphisms. -/
  map_simpleCoroot : ∀ i : p.base.support,
    toFun (corootLatticeInclusion p (simpleCorootBasis p i)) =
      δ₂.eta (Multiplicative.ofAdd (simpleCorootBasis p i)) /
        δ₁.eta (Multiplicative.ofAdd (simpleCorootBasis p i))

namespace Hom

/-- The identity morphism, the constant function `1`. -/
def id (δ : BisectorDatum p Q) : Hom δ δ where
  toFun _ := 1
  map_add _ _ := by simp
  map_simpleCoroot _ := by simp

/-- The composite of morphisms is the pointwise product of the functions. -/
def comp {δ₁ δ₂ δ₃ : BisectorDatum p Q} (ξ' : Hom δ₂ δ₃) (ξ : Hom δ₁ δ₂) : Hom δ₁ δ₃ where
  toFun y := ξ'.toFun y * ξ.toFun y
  map_add y₁ y₂ := by
    have h := congrArg₂ (· * ·) (ξ'.map_add y₁ y₂) (ξ.map_add y₁ y₂)
    calc ξ'.toFun (y₁ + y₂) * ξ.toFun (y₁ + y₂) * (ξ'.toFun y₁ * ξ.toFun y₁)⁻¹ *
          (ξ'.toFun y₂ * ξ.toFun y₂)⁻¹
        = ξ'.toFun (y₁ + y₂) * (ξ'.toFun y₁)⁻¹ * (ξ'.toFun y₂)⁻¹ *
            (ξ.toFun (y₁ + y₂) * (ξ.toFun y₁)⁻¹ * (ξ.toFun y₂)⁻¹) := by
          simp only [mul_inv]
          ac_rfl
      _ = _ := by
          rw [h, ← zpow_add]
          congr 1
          ring
  map_simpleCoroot i := by
    rw [ξ'.map_simpleCoroot i, ξ.map_simpleCoroot i, div_mul_div_cancel]

theorem map_zero {δ₁ δ₂ : BisectorDatum p Q} (ξ : Hom δ₁ δ₂) : ξ.toFun 0 = 1 := by
  have h := ξ.map_add 0 0
  have h0 : δ₁.bisector.form 0 0 - δ₂.bisector.form 0 0 = 0 := by simp
  rwa [add_zero, h0, zpow_zero, mul_inv_cancel, one_mul, inv_eq_one] at h

@[simp] theorem id_toFun (δ : BisectorDatum p Q) (y : cocharacterLattice p.torus) :
    (id δ).toFun y = 1 :=
  rfl

@[simp] theorem comp_toFun {δ₁ δ₂ δ₃ : BisectorDatum p Q} (ξ' : Hom δ₂ δ₃) (ξ : Hom δ₁ δ₂)
    (y : cocharacterLattice p.torus) : (ξ'.comp ξ).toFun y = ξ'.toFun y * ξ.toFun y :=
  rfl

theorem id_comp {δ₁ δ₂ : BisectorDatum p Q} (ξ : Hom δ₁ δ₂) : (id δ₂).comp ξ = ξ :=
  Hom.ext (funext fun _ => one_mul _)

theorem comp_id {δ₁ δ₂ : BisectorDatum p Q} (ξ : Hom δ₁ δ₂) : ξ.comp (id δ₁) = ξ :=
  Hom.ext (funext fun _ => mul_one _)

theorem comp_assoc {δ₁ δ₂ δ₃ δ₄ : BisectorDatum p Q} (ξ'' : Hom δ₃ δ₄) (ξ' : Hom δ₂ δ₃)
    (ξ : Hom δ₁ δ₂) : (ξ''.comp ξ').comp ξ = ξ''.comp (ξ'.comp ξ) :=
  Hom.ext (funext fun _ => mul_assoc _ _ _)

end Hom

/-- The bisector data for `Q` form a category, with `Hom.id` and `Hom.comp`; in Mathlib's
diagrammatic notation `ξ ≫ ξ'` is `ξ'.comp ξ`. -/
instance : Category (BisectorDatum p Q) where
  Hom := Hom
  id := Hom.id
  comp ξ ξ' := ξ'.comp ξ
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc ξ ξ' ξ'' := (Hom.comp_assoc ξ'' ξ' ξ).symm

variable (δ : BisectorDatum p Q)

/-- The sign-cocycle extension `Y × Fˣ` of the bisector, with
`(y₁, a₁) (y₂, a₂) = (y₁ + y₂, a₁ a₂ (-1) ^ D(y₁, y₂))`. -/
abbrev Carrier : Type u :=
  LatticeSignExtension F δ.bisector.form

/-- The commutator of the bisector extension is the sign of the polarization. -/
theorem carrier_commutator (x y : δ.Carrier) :
    ⁅x, y⁆ = (LatticeSignExtension.groupExtension F δ.bisector.form).inl ((-1 : Fˣ) ^
      polarization Q.form
        ((LatticeSignExtension.groupExtension F δ.bisector.form).rightHom x).toAdd
        ((LatticeSignExtension.groupExtension F δ.bisector.form).rightHom y).toAdd) := by
  rw [LatticeSignExtension.commutator, δ.bisector.polarization_eq]
  rfl

/-- The point of the pullback to the coroot lattice lying over a simple coroot, with
coefficient `η(α^∨)`. -/
def simpleCorootPoint (i : p.base.support) :
    Pullback (LatticeSignExtension.groupExtension F δ.bisector.form).rightHom
      (corootLatticeHom p) :=
  ⟨(LatticeSignExtension.mk F δ.bisector.form (corootLatticeInclusion p (simpleCorootBasis p i))
      (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))),
    Multiplicative.ofAdd (simpleCorootBasis p i)), rfl⟩

theorem simpleCorootPoint_commutator (i j : p.base.support) :
    ⁅δ.simpleCorootPoint i, δ.simpleCorootPoint j⁆ =
      (pullbackExtension (LatticeSignExtension.groupExtension F δ.bisector.form)
        (corootLatticeHom p)).inl ((-1 : Fˣ) ^
          corootPolarization p Q.form (simpleCorootBasis p i) (simpleCorootBasis p j)) := by
  apply Subtype.ext
  apply Prod.ext
  · change ⁅(δ.simpleCorootPoint i).1.1, (δ.simpleCorootPoint j).1.1⁆ = _
    rw [carrier_commutator]
    rfl
  · change ⁅Multiplicative.ofAdd (simpleCorootBasis p i),
      Multiplicative.ofAdd (simpleCorootBasis p j)⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- The comparison homomorphism of the incarnation, sending the distinguished lift of each simple
coroot to `simpleCorootPoint`. -/
def comparisonHom :
    SimplyConnectedLatticeExtension p Q.form →*
      Pullback (LatticeSignExtension.groupExtension F δ.bisector.form).rightHom
        (corootLatticeHom p) :=
  rigidifiedCorootLift p (corootPolarization p Q.form)
    (pullbackExtension (LatticeSignExtension.groupExtension F δ.bisector.form)
      (corootLatticeHom p)).inl
    (pullbackExtension_central _ _ (LatticeSignExtension.central F δ.bisector.form))
    δ.simpleCorootPoint δ.simpleCorootPoint_commutator

theorem comparisonHom_comp_inl :
    δ.comparisonHom.comp (simplyConnectedGroupExtension p Q.form).inl =
      (pullbackExtension (LatticeSignExtension.groupExtension F δ.bisector.form)
        (corootLatticeHom p)).inl :=
  rigidifiedCorootLift_comp_inl _ _ _ _ _ _

theorem rightHom_comp_comparisonHom :
    (pullbackExtension (LatticeSignExtension.groupExtension F δ.bisector.form)
        (corootLatticeHom p)).rightHom.comp δ.comparisonHom =
      (simplyConnectedGroupExtension p Q.form).rightHom := by
  apply rigidifiedCoroot_hom_ext
  · rw [MonoidHom.comp_assoc, comparisonHom_comp_inl, GroupExtension.rightHom_comp_inl,
      GroupExtension.rightHom_comp_inl]
  · intro i
    change (pullbackExtension (LatticeSignExtension.groupExtension F δ.bisector.form)
        (corootLatticeHom p)).rightHom (δ.comparisonHom (simpleCorootLift p _ i)) = _
    rw [comparisonHom, rigidifiedCorootLift_simpleCorootLift, simpleCorootLift_projection]
    rfl

/-- The incarnation of a bisector datum: the lattice datum on the bisector extension whose
comparison sends the distinguished lift of `α^∨` to `(α^∨, η(α^∨))`. -/
def incarnation : LatticeDatum p Q δ.Carrier where
  extension := LatticeSignExtension.groupExtension F δ.bisector.form
  commutator := δ.carrier_commutator
  comparison := GroupExtension.Equiv.ofMonoidHom δ.comparisonHom δ.comparisonHom_comp_inl
    δ.rightHom_comp_comparisonHom

@[simp] theorem incarnation_extension :
    δ.incarnation.extension = LatticeSignExtension.groupExtension F δ.bisector.form :=
  rfl

/-- The comparison of the incarnation sends the distinguished lift of the simple coroot `α^∨`
to the point with coroot `α^∨` and coefficient `η(α^∨)`. -/
theorem incarnation_comparison_simpleCorootLift (i : p.base.support) :
    (δ.incarnation.comparison (simpleCorootLift p (corootPolarization p Q.form) i) :
        δ.Carrier × Multiplicative (CorootLattice p)) =
      (LatticeSignExtension.mk F δ.bisector.form
          (corootLatticeInclusion p (simpleCorootBasis p i))
          (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))),
        Multiplicative.ofAdd (simpleCorootBasis p i)) := by
  change ((δ.comparisonHom (simpleCorootLift p (corootPolarization p Q.form) i) :
    Pullback _ _) : δ.Carrier × Multiplicative (CorootLattice p)) = _
  rw [comparisonHom, rigidifiedCorootLift_simpleCorootLift]
  rfl

namespace Hom

variable {δ₁ δ₂ : BisectorDatum p Q} (ξ : Hom δ₁ δ₂)

/-- The homomorphism `(y, a) ↦ (y, a ξ(y))` between the bisector extensions. -/
def carrierHom : δ₁.Carrier →* δ₂.Carrier :=
  letI := signCoefficientAction F (Y := cocharacterLattice p.torus)
  { toFun x := LatticeSignExtension.mk F δ₂.bisector.form x.right.toAdd
      (x.left * ξ.toFun x.right.toAdd)
    map_one' := by
      change LatticeSignExtension.mk F δ₂.bisector.form 0 (1 * ξ.toFun 0) = 1
      rw [ξ.map_zero, mul_one]
      rfl
    map_mul' x y := by
      obtain ⟨v, a, rfl⟩ : ∃ v a, x = LatticeSignExtension.mk F δ₁.bisector.form v a :=
        ⟨x.right.toAdd, x.left, rfl⟩
      obtain ⟨w, b, rfl⟩ : ∃ w b, y = LatticeSignExtension.mk F δ₁.bisector.form w b :=
        ⟨y.right.toAdd, y.left, rfl⟩
      rw [LatticeSignExtension.mk_mul]
      change LatticeSignExtension.mk F δ₂.bisector.form (v + w)
          (a * b * (-1 : Fˣ) ^ δ₁.bisector.form v w * ξ.toFun (v + w)) =
        LatticeSignExtension.mk F δ₂.bisector.form v (a * ξ.toFun v) *
          LatticeSignExtension.mk F δ₂.bisector.form w (b * ξ.toFun w)
      rw [LatticeSignExtension.mk_mul]
      congr 1
      have hs₁ : (-1 : Fˣ) ^ δ₁.bisector.form v w * (-1 : Fˣ) ^ δ₁.bisector.form v w = 1 := by
        rw [← zpow_add, negOne_zpow_even F ⟨_, rfl⟩]
      have hs₂ : (-1 : Fˣ) ^ δ₂.bisector.form v w * (-1 : Fˣ) ^ δ₂.bisector.form v w = 1 := by
        rw [← zpow_add, negOne_zpow_even F ⟨_, rfl⟩]
      have h := ξ.map_add v w
      rw [zpow_sub, inv_eq_of_mul_eq_one_right hs₂] at h
      generalize (-1 : Fˣ) ^ δ₁.bisector.form v w = s₁ at h hs₁ ⊢
      generalize (-1 : Fˣ) ^ δ₂.bisector.form v w = s₂ at h hs₂ ⊢
      rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at h
      rw [h]
      calc a * b * s₁ * (s₁ * s₂ * ξ.toFun w * ξ.toFun v)
          = a * b * (s₁ * s₁) * s₂ * ξ.toFun w * ξ.toFun v := by ac_rfl
        _ = _ := by
          rw [hs₁, mul_one]
          ac_rfl }

@[simp] theorem carrierHom_mk (y : cocharacterLattice p.torus) (a : Fˣ) :
    ξ.carrierHom (LatticeSignExtension.mk F δ₁.bisector.form y a) =
      LatticeSignExtension.mk F δ₂.bisector.form y (a * ξ.toFun y) :=
  rfl

theorem carrierHom_comp_inl :
    ξ.carrierHom.comp (LatticeSignExtension.groupExtension F δ₁.bisector.form).inl =
      (LatticeSignExtension.groupExtension F δ₂.bisector.form).inl :=
  MonoidHom.ext fun a => by
    change LatticeSignExtension.mk F δ₂.bisector.form 0 (a * ξ.toFun 0) =
      LatticeSignExtension.mk F δ₂.bisector.form 0 a
    rw [ξ.map_zero, mul_one]

theorem rightHom_comp_carrierHom :
    (LatticeSignExtension.groupExtension F δ₂.bisector.form).rightHom.comp ξ.carrierHom =
      (LatticeSignExtension.groupExtension F δ₁.bisector.form).rightHom :=
  MonoidHom.ext fun _ => rfl

/-- The equivalence of the bisector extensions defined by a morphism of bisector data. -/
def carrierEquiv :
    (LatticeSignExtension.groupExtension F δ₁.bisector.form).Equiv
      (LatticeSignExtension.groupExtension F δ₂.bisector.form) :=
  GroupExtension.Equiv.ofMonoidHom ξ.carrierHom ξ.carrierHom_comp_inl ξ.rightHom_comp_carrierHom

/-- A morphism of bisector data incarnates to an isomorphism of the incarnated lattice data. -/
def incarnation : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation where
  equiv := ξ.carrierEquiv
  comparison_comm x := by
    have h : ((pullbackExtensionCongr ξ.carrierEquiv (corootLatticeHom p) :
          Pullback _ _ ≃* Pullback _ _).toMonoidHom).comp δ₁.comparisonHom =
        δ₂.comparisonHom := by
      apply rigidifiedCoroot_hom_ext
      · rw [MonoidHom.comp_assoc, comparisonHom_comp_inl, comparisonHom_comp_inl]
        exact MonoidHom.ext fun a =>
          (pullbackExtensionCongr ξ.carrierEquiv (corootLatticeHom p)).map_inl a
      · intro i
        apply Subtype.ext
        change ((pullbackExtensionCongr ξ.carrierEquiv (corootLatticeHom p)
            (δ₁.comparisonHom (simpleCorootLift p _ i)) : Pullback _ _) :
              δ₂.Carrier × Multiplicative (CorootLattice p)) =
          ((δ₂.comparisonHom (simpleCorootLift p _ i) : Pullback _ _) :
              δ₂.Carrier × Multiplicative (CorootLattice p))
        rw [pullbackExtensionCongr_apply_coe, comparisonHom, comparisonHom,
          rigidifiedCorootLift_simpleCorootLift, rigidifiedCorootLift_simpleCorootLift]
        change (ξ.carrierHom (LatticeSignExtension.mk F δ₁.bisector.form
            (corootLatticeInclusion p (simpleCorootBasis p i))
            (δ₁.eta (Multiplicative.ofAdd (simpleCorootBasis p i)))),
          Multiplicative.ofAdd (simpleCorootBasis p i)) = (LatticeSignExtension.mk F
            δ₂.bisector.form (corootLatticeInclusion p (simpleCorootBasis p i))
            (δ₂.eta (Multiplicative.ofAdd (simpleCorootBasis p i))),
          Multiplicative.ofAdd (simpleCorootBasis p i))
        rw [carrierHom_mk, ξ.map_simpleCoroot i, mul_div_cancel]
    exact DFunLike.congr_fun h x

@[simp] theorem incarnation_equiv_mk (y : cocharacterLattice p.torus) (a : Fˣ) :
    ξ.incarnation.equiv (LatticeSignExtension.mk F δ₁.bisector.form y a) =
      LatticeSignExtension.mk F δ₂.bisector.form y (a * ξ.toFun y) :=
  rfl

/-- The incarnation sends the identity of a bisector datum to the identity isomorphism. -/
theorem incarnation_id (δ : BisectorDatum p Q) :
    (Hom.id δ).incarnation = LatticeDatum.Iso.refl δ.incarnation :=
  LatticeDatum.Iso.ext fun x => by
    let := signCoefficientAction F (Y := cocharacterLattice p.torus)
    obtain ⟨y, a, rfl⟩ : ∃ y a, x = LatticeSignExtension.mk F δ.bisector.form y a :=
      ⟨x.right.toAdd, x.left, rfl⟩
    rw [incarnation_equiv_mk, LatticeDatum.Iso.refl_equiv_apply, id_toFun, mul_one]

/-- The incarnation sends a composite of morphisms of bisector data to the composite of the
incarnated isomorphisms. -/
theorem incarnation_comp {δ₃ : BisectorDatum p Q} (ξ' : Hom δ₂ δ₃) :
    (ξ'.comp ξ).incarnation = ξ.incarnation.trans ξ'.incarnation :=
  LatticeDatum.Iso.ext fun x => by
    let := signCoefficientAction F (Y := cocharacterLattice p.torus)
    obtain ⟨y, a, rfl⟩ : ∃ y a, x = LatticeSignExtension.mk F δ₁.bisector.form y a :=
      ⟨x.right.toAdd, x.left, rfl⟩
    rw [incarnation_equiv_mk, LatticeDatum.Iso.trans_equiv_apply, incarnation_equiv_mk,
      incarnation_equiv_mk, comp_toFun, mul_assoc, mul_comm (ξ'.toFun y)]

end Hom

end BisectorDatum

end Langlands.Covering.BrylinskiDeligne
