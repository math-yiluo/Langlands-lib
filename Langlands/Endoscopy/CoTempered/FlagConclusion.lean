import Langlands.Endoscopy.CoTempered.FlagIdentified
import Langlands.Endoscopy.CoTempered.PacketOutput

/-! # Specialization on the standard summand of a marked integral diagram -/

noncomputable section
open scoped TensorProduct Classical
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries.Realization
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension Mixed Mixed.UpperSeries

universe u g r i o t v k a j l m n z
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false

variable {V : Type t} [Group V] [TopologicalSpace V]
  {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
  {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  {T : StarKeyData X (L.table G.extension) p}
  {Y : Index (Quadratic V)} {ψ₁ : Y.Param}
  {k₁ : ℕ} {U : OpenSubgroup X.G} {W : IntegralDiagram.{g,max g r} X.factors.b k₁ U}
  {e : Fin k₁ → ℝ} {J : W.upper.Images e}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {N : p.Counts} {y : N.Occ}
  {mark : StarMarked (L.ops G.extension) S T N y} {middle : StarMiddle mark.hnt}
  {Q : Parabolic X.G} {C : middle.model.Refined Q} (D : Realization L T Y ψ₁ C J.diagram)
  {paired : X.I.act.IntertwiningMap X.I.act}
  (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
    (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap)

open Langlands.Endoscopy.LocalFactor
local notation "E₀" => D.refined (D.atMark mark op)
local notation "M₀" => (E₀).maps
local notation "F₀" => J.diagram.compact.fiber 0
local notation "p₀" => exponents X.factors.b e 0

/-- Data on the given marked packet. The two orientations of the diagram
and the correction on the long image all refer to the same scalar. -/
structure Specialized where
  c : ℂ
  extendsAt : ExtendsAtZero X.factors.ratio c
  unit : c ≠ 0
  marked : StarAt (L.ops G.extension) p N y T (M₀)
  maximal : Function.Bijective (J.maximal 0)
  paired_bijective : Function.Bijective paired
  natural : (E₀).identification.Natural
  image : J.diagram.compact.charts.OnImage J.bottom c
  forward : ∀ f, paired ((M₀).vertical f) = c • (M₀).vertical ((M₀).top f)
  inverse : ∀ f, (F₀).right.vertical ((F₀).sorted f) = c⁻¹ • (F₀).maximal ((F₀).left.vertical f)
  onMarked : (M₀).Specialization
  even : Even X.b → ∀ f, (M₀).top f = f ∧ paired ((M₀).vertical f) = c • (M₀).vertical f
  criterion : (M₀).Acts ↔ X.Equation

local notation "Result₀" => @Specialized V _ _ L G ψ p X _ _ T Y ψ₁
  k₁ U W e J Λ S N y mark middle Q C D paired op

private theorem imageInputs (R : IntegralDiagram.ReorderingData.{g,r} W e)
    (P : W.upper.Presentations e) (opposite : Subgroup X.G)
    (flags : ReorderingFlags.{u,g} W.reorder.change.w Q.P opposite)
    (jac : (M₀).JacquetData Q opposite) : (M₀).SelectedImageInputs (E₀).column :=
  R.selected D.charts J (E₀).decomp paired (E₀).image P opposite flags jac

private theorem specialized_nonempty
    (φ : (W.w₂.act ((W.P₂.onLine e).family 0)).Equiv ((W.P₂.onLine e).family 0))
    (test : D.charts.InnerTest φ)
    (eqn : J.diagram.UnitEquation J.bottom X.factors.ratio
      (J.diagram.identify (J.diagram.P₂.identify J.diagram.w₂ φ)
        (J.diagram.I.identify J.diagram.w D.outer)))
    (image : (M₀).SelectedImageInputs (E₀).column)
    (models : ∀ p ∈ D.factors.pieces, UntwistedGL.EqualModel.{u,z,g,max g r} p.op)
    (residual : ∀ x, D.factors.mid (middle.ι x) =
      (if Even X.b then (1 : ℂ) else X.residualValue) • middle.ι x) :
    Nonempty (Result₀) := by
  have even : Even X.b → (E₀).decomp.mid = 1 := by
    intro h
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := middle.even h y
    change D.factors.mid (middle.ι x) = middle.ι x
    rw [residual, ite_eq_left h, one_smul]
  have H := @packetEquation.{u,g,r,i,o,t,v,k,a,l,z} V _ _ L G ψ p X _ _ T Y ψ₁ Q U
    J.diagram paired Λ S N y mark op mark.ρ mark.hnt middle C D J.bottom φ test eqn image
    models even (fun h x => (residual x).trans (by rw [ite_eq_right h]))
  have out := H.2.2.2.2.2
  have h := out.2.2.choose_spec
  exact ⟨⟨out.2.2.choose,h.1,h.2.1,H.1,eqn.2.1,H.2.1,out.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.1,H.2.2.1,h.2.2.2.2.2.2,H.2.2.2.1⟩⟩

variable {T₀ : Type j} [AddCommGroup T₀] [Module ℂ T₀]
  {q₀ : T₀ →ₗ[ℂ] ((L.table G.extension).group p.residual).model (selected T).val}

/-- Specialize the six integral families on the two packet inductions.
The Jacquet calculation is on the given mark, and no action by the
unknown scalar is used in the geometric or analytic hypotheses. -/
def specialize (Z : D.TensorCharts (W := W) (J := J) q₀)
    (packet : L.PacketInput G) (hy : Y.extension = G.extension)
    (block : BlockImage (L.table G.extension) (p.gl T.j) Y hy ψ₁)
    (free : ((L.table G.extension).packet p.residual).MultiplicityFree)
    (reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) D.M)
    (R : IntegralDiagram.ReorderingData.{g,r} W e) (P : W.upper.Presentations e)
    (φ : (W.w₂.act ((W.P₂.onLine e).family 0)).Equiv ((W.P₂.onLine e).family 0))
    (pure : ∀ u z, Z.left.evaluate (D.S.T.op u ⊗ₜ[ℂ] z) =
      W.middleValue e φ (Z.right.evaluate (u ⊗ₜ[ℂ] z)))
    (inner : ∀ (v : middle.model.U) (y : middle.Y),
      (C.large.symm (D.charts.extension (v ⊗ₜ[ℂ] y))).1.1 1 =
        D.charts.leftValue (φ (D.charts.rightValue.symm ((D.charts.large.symm (v ⊗ₜ[ℂ] y)).1.1 1))))
    (comparison : Images.Comparison.{g,max g r,u,m,n} X.factors J)
    (products : OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty (W.upper.rectangle p).FourProducts))
    (bij : Function.Bijective (J.maximal 0))
    (opposite : Subgroup X.G) (flags : ReorderingFlags.{u,g} W.reorder.change.w Q.P opposite)
    (jac : (M₀).JacquetData Q opposite)
    (models : ∀ p ∈ D.factors.pieces, UntwistedGL.EqualModel.{u,z,g,max g r} p.op)
    (residual : ∀ x, D.factors.mid (middle.ι x) =
      (if Even X.b then (1 : ℂ) else X.residualValue) • middle.ι x) :
    Result₀ :=
  Classical.choice (specialized_nonempty (W := W) (J := J) (mark := mark) (paired := paired) D op φ
    (D.charts.innerTest_of_pure φ inner)
    (Z.equation packet hy block free reflection R P φ pure mark comparison products bij)
    (imageInputs (W := W) (J := J) (mark := mark) (paired := paired) D op R P opposite flags jac)
    models residual)

namespace Specialized
variable {D op}

/-- The actual vertical is the quotient after the continued reordering. -/
theorem vertical (f) : (E₀).image ((M₀).vertical f) =
    J.left.quotient 0 (W.reorder.arrow (p₀) ((E₀).source f)) := (E₀).vertical f

/-- Re-inclusion recovers the normalized long intertwiner. -/
theorem long (f) : J.left.inclusion 0 ((E₀).image ((M₀).vertical f)) =
    W.long.arrow (p₀) (W.reorder.arrow (p₀) ((E₀).source f)) := by
  rw [vertical (D := D) (op := op) (mark := mark) (W := W) (J := J) (paired := paired)]
  exact DFunLike.congr_fun (J.left.factor 0) _

theorem detects (H : Result₀) : ∃ f, (M₀).vertical ((M₀).top ((M₀).into f)) ≠ 0 :=
  selected_nonzero H.onMarked

theorem unique (H : Result₀) {d : ℂ} (hd : ∀ f, paired ((M₀).vertical ((M₀).into f)) =
    d • (M₀).vertical ((M₀).top ((M₀).into f))) : d = H.c :=
  scalar_unique H.onMarked H.forward hd

theorem value (H : Result₀) (eqn : X.Equation) :
    H.c = if Even X.b then X.ambientValue else X.ambientValue / X.residualValue :=
  H.extendsAt.unique eqn

theorem test (H : Result₀) (eqn : X.Equation) : StarTest (M₀) :=
  ⟨H.onMarked,eqn,H.c,H.extendsAt,H.forward⟩

end Specialized
end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries.Realization
