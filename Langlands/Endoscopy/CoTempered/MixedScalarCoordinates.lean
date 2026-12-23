import Langlands.Endoscopy.CoTempered.MixedScalar
import Langlands.Endoscopy.CoTempered.JacquetBasis

/-! # Common coordinates of the mixed scalar equation from a Weil family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k a l

section Trace
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {h : ℕ}

/-- The character of `τ ⊠ S_l ⊠ S_m` in the product basis. -/
theorem trace_arthurBlock (τ : LRep nonarchimedean (weilSubgroup F E) h) (l m : ℕ+)
    (w : weilSubgroup F E) (d a : SL₂) :
    Matrix.trace (arthurBlock τ l m ((w,d),a)) =
      Matrix.trace (τ.val (w,1)).val * Matrix.trace (GlobalGL.arthurHom l d).val *
        Matrix.trace (GlobalGL.arthurHom m a).val := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, arthurBlock,
    GlobalGL.arthurHom_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]

end Trace

namespace MixedScalar.Coordinates

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}

/-- Coordinates from a Weil family of the inducing labels. The family supplies
the representations, the trace identities and the Jacquet basis; the names, the
cuspidal standard-module label and the catalog characters are inputs. -/
def ofFamily (names : MixedKeys.Names c) (U : c.blocks.WeilFamily) (δ : Λ)
    (size : (S.deg δ).val = c.X.dim C.ρ)
    (pres : (L.table K).Presents c.pres.residual)
    (infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors)
    (source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ})
    (catalog : ∀ P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl),
      ∀ b, (∃ n, (b, n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
        Matrix.trace (((L.table K).block P.p.residual.G P.p.residual.field_eq
          (names.block (b,l,m))).val ((w,d),a)).val = Matrix.trace (arthurBlock (U.rep b) l m
            ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a))) :
    Coordinates L c C where
  names := names
  b := δ
  size := size
  ρ := U.rep
  H := JacquetBasisA.ofFamily U pres infinitesimal source
  hm := rfl
  hr := HEq.rfl
  traces j w := U.agrees j w 1
  catalog := catalog

omit [DecidableEq W] in
/-- Every label of an original block is the label of an inducing block. -/
theorem occurs {b : W} (hb : ∃ n, (b, n) ∈ c.X.φ₀) : ∃ j, c.blocks.label j = b := by
  obtain ⟨n,hm⟩ := hb
  rw [c.blocks.blocks, CoTempered.ofFamily] at hm
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j,(Prod.mk.inj hj).1⟩

/-- Coordinates with the catalog characters prescribed by the basis classes of
the labels, so that no particular Weil model is named. The representations are
those of `StarCaseRealization.weilFamily`. -/
def ofBasis (names : MixedKeys.Names c) (δ : Λ)
    (size : (S.deg δ).val = c.X.dim C.ρ)
    (pres : (L.table K).Presents c.pres.residual)
    (infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors)
    (source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ})
    (catalog : ∀ P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl),
      ∀ b, (∃ n, (b, n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
        Matrix.trace (((L.table K).block P.p.residual.G P.p.residual.field_eq
          (names.block (b,l,m))).val ((w,d),a)).val =
          traceFunction (representative (c.blocks.basis b))
              (((c.T.field.atRank P.change.same).atRank P.p.same).move w) *
            Matrix.trace (GlobalGL.arthurHom l d).val *
            Matrix.trace (GlobalGL.arthurHom m a).val) :
    Coordinates L c C :=
  ofFamily names c.blocks.weilFamily δ size pres infinitesimal source
    fun P b hb l m w d a => by
      obtain ⟨j,rfl⟩ := occurs hb
      rw [catalog P _ hb, trace_arthurBlock, (c.blocks.weilFamily.realizes j).trace]

end MixedScalar.Coordinates
end Langlands.Endoscopy.CoTempered
