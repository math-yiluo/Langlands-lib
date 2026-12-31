import Langlands.Endoscopy.CoTempered.FlagJoint
import Langlands.Endoscopy.CoTempered.FlagPacket
import Langlands.Endoscopy.CoTempered.ResidualDualityProof
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof

/-! # The two tensor identifications over the marked packet -/

noncomputable section
open scoped TensorProduct Classical
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries.Realization
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension Mixed Mixed.UpperSeries

universe u g r i o t v k a j l m n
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
  {A : SortedModel X} {Q : Parabolic X.G} {C : A.Refined Q}
  {k₁ : ℕ} {U : OpenSubgroup X.G} {W : IntegralDiagram.{g,max g r} X.factors.b k₁ U}
  {e : Fin k₁ → ℝ} {J : W.upper.Images e}
  (D : Realization L T Y ψ₁ C J.diagram)
  {T₀ : Type j} [AddCommGroup T₀] [Module ℂ T₀]
  (q₀ : T₀ →ₗ[ℂ] ((L.table G.extension).group p.residual).model (selected T).val)

local notation "F" => J.diagram

/-- Evaluate both quotient maps in the two inner tensor coordinates. The
third identity concerns only the action on the unprojected slices. -/
structure TensorCharts where
  first : Inside (W.P₁.onLine e) J.I
  second : Inside (W.wP₁.onLine e) (J.I.translate J.w)
  left : TensorQuotient first D.S.q.toLinearMap q₀ D.maximal.value
  right : TensorQuotient second D.S.q.toLinearMap q₀ D.maximal.value
  source : ∀ f x, D.maximal.value ((J.left.quotient 0 f).1.1 x) =
    TensorProduct.map D.S.q.toLinearMap q₀ (left.slice 0 x f)
  target : ∀ f x, D.maximal.value ((J.right.quotient 0 f).1.1 x) =
    TensorProduct.map D.S.q.toLinearMap q₀ (right.slice 0 x f)
  middle : ∀ f x, left.slice 0 x (J.atOne f) =
    TensorProduct.map D.S.T.op.toLinearMap LinearMap.id (right.slice 0 x f)

namespace TensorCharts
variable {D q₀} (Z : D.TensorCharts (W := W) (J := J) q₀)

def slices : (F).Slices D.maximal D.S q₀ where
  slice := Z.left.slice 0
  translatedSlice := Z.right.slice 0
  left := Z.source
  right := Z.target
  atOne := Z.middle

variable (packet : L.PacketInput G) (hy : Y.extension = G.extension)
  (block : BlockImage (L.table G.extension) (p.gl T.j) Y hy ψ₁)
  (free : ((L.table G.extension).packet p.residual).MultiplicityFree)
  (reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) D.M)

include packet block free reflection Z in
theorem quotient (f) : J.I.identify J.w D.outer (J.right.quotient 0 f) =
    J.left.quotient 0 (J.atOne f) := by
  let proj := D.maximal.value.symm.toLinearMap.comp (TensorProduct.map D.S.q.toLinearMap q₀)
  have h : D.outer.toLinearEquiv.toLinearMap.comp proj =
      proj.comp (TensorProduct.map D.S.T.op.toLinearMap LinearMap.id) := by
    apply TensorProduct.ext'
    intro u z
    exact D.outer_chart packet hy block free reflection u (q₀ z)
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change D.outer ((J.right.quotient 0 f).1.1 x) = (J.left.quotient 0 (J.atOne f)).1.1 x
  have h₁ := D.maximal.value.eq_symm_apply.mpr (Z.target f x)
  have h₂ := D.maximal.value.eq_symm_apply.mpr (Z.source (J.atOne f) x)
  rw [h₁,h₂,Z.middle]
  exact LinearMap.congr_fun h _

variable (R : IntegralDiagram.ReorderingData.{g,r} W e) (P : W.upper.Presentations e)
  (φ : (W.w₂.act ((W.P₂.onLine e).family 0)).Equiv ((W.P₂.onLine e).family 0))
  (pure : ∀ u z, Z.left.evaluate (D.S.T.op u ⊗ₜ[ℂ] z) =
    W.middleValue e φ (Z.right.evaluate (u ⊗ₜ[ℂ] z)))

include pure in
theorem value (f x) : (J.atOne f).1.1 x = W.middleValue e φ (f.1.1 x) := by
  have h : Z.left.evaluate.comp (TensorProduct.map D.S.T.op.toLinearMap LinearMap.id) =
      (W.middleValue e φ).comp Z.right.evaluate := by
    apply TensorProduct.ext'
    intro u z
    exact pure u z
  rw [← Z.left.evaluate_slice (J.atOne f), Z.middle, ← Z.right.evaluate_slice f x]
  exact LinearMap.congr_fun h _

include packet block free reflection R P pure in
/-- The identifications in the packet coordinates respect the continued
reordering and the quotient on all smooth sections. -/
theorem natural : ((F).identify ((F).P₂.identify (F).w₂ φ) ((F).I.identify (F).w D.outer)).Natural :=
  ⟨R.square J P φ (Z.value φ pure), Z.quotient packet hy block free reflection⟩

variable {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {N : p.Counts} {y : N.Occ}
  (mark : StarMarked (L.ops G.extension) S T N y)
  (comparison : Images.Comparison.{g,max g r,u,m,n} X.factors J)
  (products : OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty (W.upper.rectangle p).FourProducts))
  (bij : Function.Bijective (J.maximal 0))

include packet block free reflection R P pure mark comparison products bij in
/-- Keep the original bottom family and compare the two normalizations
using duality of the residual ordinary parameter of the mark. -/
theorem equation : (F).UnitEquation J.bottom X.factors.ratio
    ((F).identify ((F).P₂.identify (F).w₂ φ) ((F).I.identify (F).w D.outer)) := by
  have hs := completeReducibility X.factors.F X.factors.E X.factors.n
  have dual := residualDuality T (hs.2 _) (hs.1 _) mark.ordinary.key mark.ordinary.coord
    mark.ordinary.φ mark.ordinary.parameter _ mark.ordinary.decomposes
  exact (F).unitEquation_of J.bottom X.factors.ratio _
    (Z.natural packet hy block free reflection R P φ pure)
    ⟨bij,comparison.atZero P products bij.1 dual⟩

end TensorCharts
end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries.Realization
