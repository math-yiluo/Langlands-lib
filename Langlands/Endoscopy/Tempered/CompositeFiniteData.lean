import Langlands.Endoscopy.Tempered.CompositeCycleMatchStatement
import Langlands.Endoscopy.Real.FiniteLocalComparison
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Group.GL.OppositeBlocks
import Langlands.Group.HaarModulus
import Langlands.Representation.Induction.BlockFactors
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.BaseChange.PseudoCoefficient

/-! # Composite twisted GL data over a nonarchimedean field -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered.CompositeFinite

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a s p q t

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  Real.PinnedTransfer.addM Real.PinnedTransfer.moduleM

section GeneralLinearGroup

variable (E : Type g) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] (n : ℕ)

/-- `GL(n,E)` as a local group: Borel σ-algebra, the given Haar measure, and the
whole group as identity component. -/
def glGroup (μ : @Measure (GeneralLinear n E) (borel _))
    (hμ : letI := borel (GeneralLinear n E); μ.IsHaarMeasure) : LocalGroup.{g} :=
  letI := borel (GeneralLinear n E)
  haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  { X := GeneralLinear n E
    haar := μ
    isHaar := hμ
    identity := ⊤ }

end GeneralLinearGroup

section Composite

variable {Q : Type u}

/-- The factor pairs of a composite elliptic twisted endoscopic datum. Over `E = F`
one factor is `SO(2a+1)` with `a > 0` (dual `Sp(2a)`) and the other is `Sp(2b)` or
an even orthogonal group of positive degree (dual `SO(2b+1)` or `SO(2b)`). Over a
quadratic `E` both factors are unitary groups of positive rank. -/
def Composite : Index Q → Index Q → Prop
  | .oddSO a, .sp _ => 0 < a
  | .oddSO a, .evenO b _ _ => 0 < a ∧ 0 < b
  | .sp _, .oddSO a => 0 < a
  | .evenO b _ _, .oddSO a => 0 < b ∧ 0 < a
  | .unitary _ a, .unitary _ b => 0 < a ∧ 0 < b
  | _, _ => False

theorem Composite.degree_pos {Gp Gm : Index Q} (h : Composite Gp Gm) :
    0 < Gp.degree ∧ 0 < Gm.degree := by
  cases Gp <;> cases Gm <;> simp_all [Composite, Index.degree]

end Composite

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- A discrete tempered parameter: no paired part and distinct blocks. -/
def DiscreteKey (B : PacketTable.{u,v,w,i,g,r,o} K) (y : Key K) : Prop :=
  y.G.Tempered y.ψ ∧ (B.P y).bad = 0 ∧ Function.Injective (B.P y).block

/-- The two keys of a composite datum, indexed by the blocks of the Levi. -/
abbrev keys (yp ym : Key K) : Fin 2 → Key K := ![yp, ym]

/-- The block shape `(n₊, n₋)` of `GL(n₊ + n₋)`. -/
def shape (yp ym : Key K) (h : 0 < yp.G.degree ∧ 0 < ym.G.degree) :
    GeneralLinear.BlockShape (yp.G.degree + ym.G.degree) where
  length := 2
  size j := (keys yp ym j).G.degree
  positive j := by fin_cases j <;> simp [h.1, h.2]
  sum_eq := by simp [Fin.sum_univ_two]

/-- The normalizing character `δ_P^{1/2}` of the upper block parabolic, computed
intrinsically from the action of the Levi on the Haar measure of the unipotent
radical, and pulled back to the block Levi. -/
def leviHalfModulus {E : Type g} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {m : ℕ} (S : GeneralLinear.BlockShape m) :
    S.Levi E →* ℂˣ :=
  haveI : LocallyCompactSpace (S.unipotentSubgroup E) :=
    (S.isClosed_unipotentSubgroup E).isClosedEmbedding_subtypeVal.locallyCompactSpace
  (HaarModulus.halfCharacter (S.unipotentSubgroup E) (S.leviSubgroup E)
    (S.leviSubgroup_le_normalizer_unipotentSubgroup E)).comp (S.leviEquiv E).toMonoidHom

/-- Local data at the given nonarchimedean place for the composite datum with keys
`yp`, `ym`: the fields and the twist, the discrete parameters, the generic
representation of `GL(n,E)` with its Whittaker-normalized operator and the twisted
transfer, and the identification of the representation with the one attached to
`φ₊ ⊞ φ₋`. -/
structure Local (B : PacketTable.{u,v,w,i,g,r,o} K) (Dt : B.Transfers.{u,v,w,i,g,r,o,a})
    (yp ym : Key K) where
  F : Type g
  E : Type g
  [fieldF : Field F]
  [valuedF : ValuativeRel F]
  [topF : TopologicalSpace F]
  [localF : IsNonarchimedeanLocalField F]
  [charZero : CharZero F]
  [fieldE : Field E]
  [valuedE : ValuativeRel E]
  [topE : TopologicalSpace E]
  [localE : IsNonarchimedeanLocalField E]
  [algebra : Algebra F E]
  continuous_algebraMap : Continuous (algebraMap F E)
  σ : E ≃ₐ[F] E
  involution : σ * σ = 1
  continuous_σ : Continuous σ
  fixed : ∀ x : E, σ x = x → x ∈ Set.range (algebraMap F E)
  finrank_one : σ = 1 → Module.finrank F E = 1
  finrank_two : σ ≠ 1 → Module.finrank F E = 2
  field_eq : K = none ↔ σ = 1
  composite : Composite yp.G ym.G
  discretePlus : DiscreteKey B yp
  discreteMinus : DiscreteKey B ym
  pinned : Real.PinnedTransfer.{g,s,r,p,q,t}
    (glTwist σ (yp.G.degree + ym.G.degree) involution)
  irreducible : pinned.π.IsIrreducible
  targetFunction : pinned.target.Test →ₗ[ℂ]
    (B.S.Point (B.P yp).group × B.S.Point (B.P ym).group → ℂ)
  packetValue : ∀ (b : pinned.target.Test) (k : ℕ)
    (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
    (hm : Fin k → B.S.ConnectedTest (B.P ym).group),
    targetFunction b = ∑ j, B.S.tensor (hp j) (hm j) →
    pinned.stable (pinned.target.classOf b) =
      ∑ j, B.S.connectedValue (B.P yp) (B.packet yp) (hp j) *
        B.S.connectedValue (B.P ym) (B.packet ym) (hm j)
  chart : ∀ j : Fin 2,
    GeneralLinear ((keys yp ym j).G.degree) E ≃ₜ* (Dt.gl (keys yp ym j)).glGroup.X
  chart_twist : ∀ j h, chart j (glTwist σ _ involution h) = (Dt.gl (keys yp ym j)).twist (chart j h)
  normalizing : Induction.SmoothCharacter ℂ ((shape yp ym composite.degree_pos).Levi E)
  normalizing_eq : normalizing.toMonoidHom = leviHalfModulus (shape yp ym composite.degree_pos)
  attached : Nonempty (pinned.π.Equiv ((shape yp ym composite.degree_pos).productInducedOf
    normalizing fun j =>
      ((Dt.gl (keys yp ym j)).glGroup.model (Dt.gl (keys yp ym j)).rep).representation.comp
        (chart j).toMonoidHom))

namespace Local

attribute [instance] Local.fieldF Local.valuedF Local.topF Local.localF Local.charZero
  Local.fieldE Local.valuedE Local.topE Local.localE Local.algebra

variable {B : PacketTable.{u,v,w,i,g,r,o} K} {Dt : B.Transfers.{u,v,w,i,g,r,o,a}}
  {yp ym : Key K} (L : Local.{u,v,w,i,g,r,o,a,s,p,q,t} B Dt yp ym)

/-- The twist `θ` of `GL(n,E)`, `n = n₊ + n₋`. -/
abbrev theta : GeneralLinear (yp.G.degree + ym.G.degree) L.E ≃*
    GeneralLinear (yp.G.degree + ym.G.degree) L.E :=
  glTwist L.σ (yp.G.degree + ym.G.degree) L.involution

/-- `GL(n,E)` with the Haar measure of the pinned transfer. -/
def group : LocalGroup.{g} :=
  glGroup L.E (yp.G.degree + ym.G.degree) L.pinned.μ L.pinned.haar

/-- The descended operator intertwines `π` with `π ∘ θ`. -/
theorem op_intertwine (z : GeneralLinear (yp.G.degree + ym.G.degree) L.E) (x : L.pinned.V) :
    L.pinned.op (L.pinned.π z x) = L.pinned.π (L.theta z) (L.pinned.op x) := by
  obtain ⟨m, rfl⟩ := L.pinned.onto x
  rw [← L.pinned.equivariant, L.pinned.descends, L.pinned.descends,
    L.pinned.twist.intertwine, L.pinned.equivariant]

/-- The smooth representation `π` of the pinned transfer. -/
def smooth : SmoothRep.{0,g,r} ℂ L.group.X :=
  SmoothRep.of L.pinned.π L.pinned.admissible.1

/-- The isomorphism class of `π`. -/
def irrClass : SmoothRep.IrreducibleIsoClass.{0,g,r} ℂ L.group.X :=
  SmoothRep.irreducibleIsoClass L.smooth L.irreducible

theorem nonempty_equiv :
    Nonempty (L.irrClass.exists_eq.choose.representation.Equiv L.pinned.π) := by
  obtain ⟨hB, h⟩ := L.irrClass.exists_eq.choose_spec
  exact (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hB L.irreducible).1 h

/-- The isomorphism class of `π` as an admissible irreducible class of `GL(n,E)`. -/
def rep : L.group.Irr :=
  ⟨L.irrClass, isAdmissible_of_equiv L.nonempty_equiv.some.symm L.pinned.admissible⟩

/-- The chosen equivalence between the model of the class and `π`. -/
def modelEquiv : (L.group.model L.rep).representation.Equiv L.pinned.π :=
  L.nonempty_equiv.some

theorem modelEquiv_apply (z : L.group.X) (x : L.group.model L.rep) :
    L.modelEquiv.toLinearEquiv ((L.group.model L.rep).representation z x) =
      L.pinned.π z (L.modelEquiv.toLinearEquiv x) :=
  LinearMap.congr_fun (L.modelEquiv.isIntertwining' z) x

/-- The descended Whittaker-normalized operator, transported to the model. -/
def extension : (L.group.model L.rep) ≃ₗ[ℂ] (L.group.model L.rep) :=
  L.modelEquiv.toLinearEquiv ≪≫ₗ L.pinned.op ≪≫ₗ L.modelEquiv.toLinearEquiv.symm

theorem modelEquiv_extension (x : L.group.model L.rep) :
    L.modelEquiv.toLinearEquiv (L.extension x) = L.pinned.op (L.modelEquiv.toLinearEquiv x) :=
  LinearEquiv.apply_symm_apply _ _

theorem extension_intertwines (z : L.group.X) (x : L.group.model L.rep) :
    L.extension ((L.group.model L.rep).representation z x) =
      (L.group.model L.rep).representation (L.theta z) (L.extension x) := by
  apply L.modelEquiv.toLinearEquiv.injective
  calc L.modelEquiv.toLinearEquiv (L.extension ((L.group.model L.rep).representation z x))
      = L.pinned.op (L.modelEquiv.toLinearEquiv ((L.group.model L.rep).representation z x)) :=
        L.modelEquiv_extension _
    _ = L.pinned.op (L.pinned.π z (L.modelEquiv.toLinearEquiv x)) := by
        rw [L.modelEquiv_apply]
    _ = L.pinned.π (L.theta z) (L.pinned.op (L.modelEquiv.toLinearEquiv x)) :=
        L.op_intertwine z _
    _ = L.pinned.π (L.theta z) (L.modelEquiv.toLinearEquiv (L.extension x)) := by
        rw [L.modelEquiv_extension]
    _ = L.modelEquiv.toLinearEquiv
          ((L.group.model L.rep).representation (L.theta z) (L.extension x)) :=
        (L.modelEquiv_apply _ _).symm

/-- In the coordinates of the standard module, the extension is the descent of the
Whittaker-normalized operator on the standard module. -/
theorem extension_descends (m : L.pinned.M) :
    L.extension (L.modelEquiv.toLinearEquiv.symm (L.pinned.projection m)) =
      L.modelEquiv.toLinearEquiv.symm (L.pinned.projection (L.pinned.twist.op m)) := by
  apply L.modelEquiv.toLinearEquiv.injective
  rw [modelEquiv_extension, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    L.pinned.descends]

/-- The descended operator fixes every linear form on `π` whose pull-back to the
standard module is a multiple of the given Whittaker functional. -/
theorem op_whittaker (ℓ : L.pinned.V →ₗ[ℂ] ℂ) (c : ℂ)
    (h : ℓ ∘ₗ L.pinned.projection = c • L.pinned.functional.val) (x : L.pinned.V) :
    ℓ (L.pinned.op x) = ℓ x := by
  obtain ⟨m, rfl⟩ := L.pinned.onto x
  have key : ∀ m', ℓ (L.pinned.projection m') = c * L.pinned.functional.val m' := fun m' =>
    LinearMap.congr_fun h m'
  rw [L.pinned.descends, key, key, L.pinned.twist.normalized]

/-- The genuine composite datum:`GL(n,E)` with the pinned Haar measure, the class
of `π`, the descended Whittaker-normalized operator, the twist `θ`, and matching
through the pinned transfer: `f` matches the function `h` on `G₊ × G₋` when both
are the two components of one matching test. -/
def toCompositeData : CompositeData.{u,v,w,i,g,r,o,a} B yp ym where
  glGroup := L.group
  rep := L.rep
  extension := L.extension
  twist := L.theta
  intertwines := L.extension_intertwines
  Embedding := PUnit
  embedding := PUnit.unit
  matching _ f h := ∃ x : L.pinned.X,
    L.pinned.realize (L.pinned.left x) = f ∧ L.targetFunction (L.pinned.right x) = h

/-- The group of the composite datum is `GL(n,E)` with the pinned Haar measure. -/
theorem toCompositeData_haar : L.toCompositeData.glGroup.haar = L.pinned.μ := rfl

theorem toCompositeData_twist (z : L.group.X) : L.toCompositeData.twist z = L.theta z := rfl

/-- The twisted character of the composite datum is the twisted trace of `π`
composed with the descended Whittaker-normalized operator. -/
theorem extendedTheta_eq (f : SchwartzBruhat L.group.X) :
    L.toCompositeData.extendedTheta f =
      (letI := borel (GeneralLinear (yp.G.degree + ym.G.degree) L.E)
       haveI : BorelSpace (GeneralLinear (yp.G.degree + ym.G.degree) L.E) := ⟨rfl⟩
       haveI := L.pinned.haar
       twistedDistribution L.pinned.μ L.pinned.π L.pinned.admissible
        L.pinned.op.toLinearMap f) := by
  let _ := borel (GeneralLinear (yp.G.degree + ym.G.degree) L.E)
  have _ : BorelSpace (GeneralLinear (yp.G.degree + ym.G.degree) L.E) := ⟨rfl⟩
  have _ := L.pinned.haar
  exact congrArg (fun T => T f) (twistedDistribution_eq_of_equivariant (G := L.group.X)
    (μ := L.group.haar)
    (L.group.model L.rep).representation L.rep.property L.pinned.π L.pinned.admissible
    L.extension.toLinearMap L.pinned.op.toLinearMap L.modelEquiv.toLinearEquiv
    L.modelEquiv_apply L.modelEquiv_extension)

/-- The pair of forms at the given place: the twisted trace of `π` with the descended
operator, and the stable form, on the matching tests of the pinned transfer. -/
def forms : Real.LocalFormPair.{p} := L.pinned.forms

/-- Every matching pair of the composite datum is realized by one matching test of
the pinned transfer, on which the two pinned forms are the twisted character and
the product of the two stable packet values. -/
theorem exists_forms_of_matches (f : SchwartzBruhat L.toCompositeData.glGroup.X) {k : ℕ}
    (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
    (hm : Fin k → B.S.ConnectedTest (B.P ym).group)
    (h : L.toCompositeData.Matches f hp hm) :
    ∃ x : L.forms.Test, L.forms.twisted x = L.toCompositeData.extendedTheta f ∧
      L.forms.stable x = L.toCompositeData.value hp hm := by
  obtain ⟨x, rfl, hb⟩ := h
  exact ⟨x, (L.extendedTheta_eq _).symm, L.packetValue (L.pinned.right x) k hp hm hb⟩

end Local

end Langlands.Endoscopy.Tempered.CompositeFinite
