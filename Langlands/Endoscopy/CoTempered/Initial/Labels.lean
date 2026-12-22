import Langlands.Endoscopy.CoTempered.Initial.Coordinates
import Langlands.Endoscopy.CoTempered.Initial.Characters
import Langlands.Endoscopy.CoTempered.GoodPartValues
noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W)

local notation "F₀" => c.X.D.factors
local notation "G₀" => weilSubgroup c.X.D.factors.F c.X.D.factors.E

set_option maxHeartbeats 500000 in
theorem TemperedBlockLabels.faithful {y : Key K} {F : StarFactors.{u}}
    {g₀ : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F} {e : StarCoordinates F y.G g₀}
    {basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)}
    {A : TableLabels B W} (L : TemperedBlockLabels A basis y e) (cat : BlockTraceCatalog B)
    (i j : (B.P y).I) (h : A.label y i = A.label y j) :
    (B.P y).block i = (B.P y).block j := by
  apply (cat y y _ _).mpr
  intro w v hw d z
  have he : e.move w = e.move v := Subtype.ext (by rw [e.agrees,e.agrees,hw])
  obtain ⟨A,Q,hA,hQ,ht⟩ :=
    (initialWeilMatch basis (L.simple i) (L.simple j) (L.label i) (L.label j)).mpr
      (congrArg Prod.fst h.symm)
  rw [L.trace_eq,L.trace_eq,h,he]
  congr 1
  calc
    _ = trace (Q * (A * (L.base i (e.move v)).val)) := by rw [← Matrix.mul_assoc,hQ,Matrix.one_mul]
    _ = _ := by rw [trace_mul_comm,ht,Matrix.mul_assoc,hA,Matrix.mul_one]

namespace InitialOrdinary

theorem tensorTrace {a : ℕ} {n : ℕ+} (M : ComplexGL (a * n.val)) (A : ComplexGL a)
    (d : SL₂) (h : ∀ i j r s, M.val (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s)) =
      A.val i j * GlobalGL.arthurEntry n d r s) :
    trace M.val = trace A.val * trace (GlobalGL.arthurHom n d).val := by
  unfold trace
  rw [← Equiv.sum_comp (finProdFinEquiv (m := a) (n := n.val)),Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [diag_apply,h]
  rfl

set_option maxHeartbeats 500000 in
theorem residualLabel (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (j : (B.P c.T.τ).I) (hn : ¬Even c.X.D.b) (hj : HEq c.X.D.eτ (some j))
    (L : InitialTemperedLabels T c c.T.τ c.T.fieldτ) :
    T.L.label c.T.τ j = (c.X.block,1) := by
  obtain ⟨i,hi,ht⟩ := c.T.oddGood (Nat.not_even_iff_odd.mp hn) hg
  have hij : i = j := Option.some.inj (eq_of_heq (hi.symm.trans hj))
  subst i
  have he (w : G₀) (d : SL₂) :
      trace (L.base j w).val * trace (GlobalGL.arthurHom (T.L.label c.T.τ j).2.toPNat' d).val =
      trace ((F₀).ρ w).val * trace (GlobalGL.arthurHom (F₀).a d).val := by
    obtain ⟨v,rfl⟩ := c.T.fieldτ.move.surjective w
    rw [← L.trace_eq j v d 1,ht]
    exact tensorTrace _ _ _ ((F₀).deligne _ d)
  obtain ⟨hb,ha⟩ := matchLabel c.blocks.basis (L.base j) (F₀).ρ (L.simple j)
    (F₀).simpleρ (L.label j) c.blocks.gl (F₀).h.pos he
  apply Prod.ext hb
  exact (PNat.toPNat'_coe (L.pos j)).symm.trans ((congrArg Subtype.val ha).trans c.X.gl)

end InitialOrdinary
end Langlands.Endoscopy.CoTempered
