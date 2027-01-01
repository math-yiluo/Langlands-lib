import Langlands.Endoscopy.Classification.AubertRowScale
import Langlands.Endoscopy.Classification.LocalPrincipalMatrixRays

/-! # Measured central translations under a change of principal normalization -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer Langlands.GroupScheme HarmonicAnalysis PrincipalCuts TwistedAubert
open scoped PointInstances
universe u v w i g r o a b d k m n

namespace PrincipalCuts
section Rows
variable {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {rows rows' : Set (Row U V θ)}

/-- Every pair of measured orbit lists in the first system occurs in the second.
The factors on the twisted list can differ. -/
def Reweights (rows rows' : Set (Row U V θ)) : Prop :=
  ∀ R ∈ rows, ∃ f : Orbit U θ → ℂˣ, { R with factor := f } ∈ rows'

theorem Reweights.saturate (h : Reweights rows rows') :
    Reweights (saturation rows) (saturation rows') := by
  intro R hr
  change RepresentativeClosure rows R at hr
  induction hr with
  | base hr =>
    obtain ⟨f,hf⟩ := h _ hr
    exact ⟨f,RepresentativeClosure.base hf⟩
  | @change R S _ hs c ih =>
    obtain ⟨f,hf⟩ := ih
    let k : Orbit U θ → ℂˣ := fun x => if hx : x ∈ S.source then f (c.src.symm ⟨x,hx⟩).val else 1
    refine ⟨k, RepresentativeClosure.change hf hs
      ⟨c.src,c.tgt,?_,c.twisted,c.stable⟩⟩
    intro i
    change f i.val = k (c.src i).val
    simp only [k, dite_eq_left (c.src i).property, Subtype.coe_eta, Equiv.symm_apply_apply]

theorem MeasuredMotion.reweight {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : LocalGroup.{m}} {J : LocalGroup.{n}} {τ : MulAut I.X}
    {D : Descent U θ I τ} {Q : Descent V 1 J 1} {X : Set I.X} {Y : Set J.X}
    {z : Fˣ →ₜ* Subgroup.center I.X} {w : Fˣ →ₜ* Subgroup.center J.X} {t : Fˣ}
    (h : MeasuredMotion D Q rows X Y z w t) (forward : Reweights rows rows')
    (back : Reweights rows' rows) : MeasuredMotion D Q rows' X Y z w t := by
  intro R hr hx hy
  obtain ⟨f,hf⟩ := back R hr
  obtain ⟨hi,hj,p,hp,ev⟩ := h _ hf hx hy
  refine ⟨hi,hj,p,hp,?_⟩
  filter_upwards [ev] with a ha hpa
  obtain ⟨T,hT,ht⟩ := ha hpa
  obtain ⟨q,hq⟩ := forward T hT
  exact ⟨_,hq,ht⟩

end Rows

variable {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable E}
    {N : NormData α (Iso.refl T)} {M : Rational.MatchingData N P S}
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    [SecondCountableTopology U.X] [SecondCountableTopology V.X]
    {C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ}
    {B : OrbitChart (Rational.group S.dg) V 1 1}

theorem Rational.MatchingData.reweights {M' : Rational.MatchingData N P S}
    (hreps : M.reps = M'.reps) :
    Reweights (Row.push C B '' M.fixed) (Row.push C B '' M'.fixed) := by
  rintro _ ⟨_,⟨δ,rfl⟩,rfl⟩
  let R := Rational.row M'.factors M'.trivial M'.sourceConverges M'.ordinary M'.targetConverges M'.reps δ
  refine ⟨(R.push C B).factor, R, ⟨δ,rfl⟩, ?_⟩
  cases M
  cases M'
  dsimp only at hreps
  cases hreps
  rfl

theorem CentralRay.scaled {I : LocalGroup.{m}} {J : LocalGroup.{n}} {τ : MulAut I.X}
    {D : Descent U θ I τ} {Q : Descent V 1 J 1} {X : Set I.X} {Y : Set J.X}
    {a : Subgroup.center I.X} {b : Subgroup.center J.X} {c : ℂˣ} {l : ℕ}
    (h : CentralRay M C B D Q X Y a b c l) (s : ℂˣ) (hr : M.reps = (M.scaled s).reps) :
    CentralRay (M.scaled s) C B D Q X Y a b c l := by
  obtain ⟨z,w,A,t,hz,hw,hc,hm,hA⟩ := h
  exact ⟨z,w,A,t,hz,hw,hc,hm.reweight (Rational.MatchingData.reweights hr).saturate
    (Rational.MatchingData.reweights hr.symm).saturate,hA⟩

end PrincipalCuts

namespace PacketTable.GLComparison.PrincipalData
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} {M : Rational.MatchingData N P S}
    {C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist}
    {J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1}
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]
    {A : Y.PrincipalData}

theorem RationalRays.scaled (h : A.RationalRays M C J) (s : ℂˣ)
    (hr : M.reps = (M.scaled s).reps) : A.RationalRays (M.scaled s) C J := by
  intro q hq φ ψ
  obtain ⟨U,V,χ,hU,hV,ev⟩ := h q hq φ ψ
  refine ⟨U,V,χ,hU,hV,?_⟩
  filter_upwards [ev] with l hl
  obtain ⟨X,Z,hx,hz,hpin,hc⟩ := hl
  exact ⟨X,Z,hx,hz,hpin,fun j => (hc j).scaled s hr⟩

theorem MatrixRays.scaled (h : A.MatrixRays M C J) (s : ℂˣ)
    (hr : M.reps = (M.scaled s).reps) : A.MatrixRays (M.scaled s) C J := by
  intro q hq
  obtain ⟨a,w,X,Z,χ,hx,hz,ev⟩ := h q hq
  refine ⟨a,w,X,Z,χ,hx,hz,?_⟩
  filter_upwards [ev] with l hl
  exact ⟨hl.1,fun j => (hl.2 j).scaled s hr⟩

end PacketTable.GLComparison.PrincipalData
end Langlands.Endoscopy.Classification
