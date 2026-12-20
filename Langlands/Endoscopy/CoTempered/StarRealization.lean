import Langlands.Endoscopy.CoTempered.StarCases
import Langlands.Endoscopy.Parameter.WeilArthurBlock

/-! # Occurrences and Weil classes for the scalar equation

Coordinates in a packet table for the three marked representations, the
single GL factor, and the blocks in the good-parity induction.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u g r i o w t v k

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  (B : PacketTable.{t,v,k,i,g,r,o} K)

/-- The full paired packet at the specified key with a marked occurrence. -/
def StarMember.ofKey (x : Key K) (j : (B.packet x).Occ) : StarMember.{g,r,i,o} where
  group := B.group x
  J := (B.P x).I
  family := (B.P x).family
  packet := B.packet x
  occ := j

/-- Inclusion of the Weil group used for the standard representation into
that of the ground field. -/
def ground (G : Index (Quadratic V)) : G.Weil → V := by
  cases G with
  | unitary _ _ => exact fun w => w.val
  | _ => exact id

/-- Coordinates of a parameter in the same common closure as the factors. -/
structure StarCoordinates (A : StarFactors.{u}) (G : Index (Quadratic V))
    (base : V ≃ₜ* localWeilGroup A.F) where
  move : G.Weil ≃ₜ* ↥(weilSubgroup A.F A.E)
  agrees : ∀ w, (move w).val = base (ground G w)

variable {B} {x : Key K}

/-- The generator of the inserted good block, or the trivial component for a
block of the other type. The two inserted copies agree in the quotient. -/
def starGenerator (p : B.Presentation x) (j : Fin p.t) : Option (B.P x).I :=
  if h : B.C.goodType (B.P x).group (p.gl j) then
    some (p.places (.inr (⟨j, h⟩, false))) else none

/-- Realize the labels in a one-block presentation and the tempered residual
packet. Trace identities compare the parameters on both copies of `SL₂`.
This part is independent of the choice of intertwining operators. -/
structure StarKeyData (D : StarData.{u,g,r,i,o}) (B : PacketTable.{t,v,k,i,g,r,o} K)
    {x : Key K} (p : B.Presentation x) where
  one : p.t = 1
  j : Fin p.t
  τ : Key K
  same : x.G.SameFamily τ.G
  temp : τ.G.Tempered τ.ψ
  ambientOcc : (B.packet x).Occ
  inducingOcc : (B.packet p.residual).Occ
  residualOcc : (B.packet τ).Occ
  ambient : D.ambient = StarMember.ofKey B x ambientOcc
  inducing : D.inducing = StarMember.ofKey B p.residual inducingOcc
  residual : D.residual = StarMember.ofKey B τ residualOcc
  su : HEq D.su (starGenerator p j)
  base : V ≃ₜ* localWeilGroup D.factors.F
  extension : K = none ↔ D.factors.lift = none
  field : StarCoordinates D.factors x.G base
  field₀ : StarCoordinates D.factors p.residual.G base
  fieldτ : StarCoordinates D.factors τ.G base
  degree₀ : p.residual.G.degree = D.factors.n
  degreeτ : τ.G.degree = D.nτ
  ldim : B.C.lDim (p.gl j) = D.factors.h.val * D.factors.a.val
  adim : B.C.arthurDim (p.gl j) = D.b
  gl : ∀ w d a, Matrix.trace ((B.block x.G x.field_eq (p.gl j)).val ((w,d),a)).val =
    Matrix.trace (D.factors.gl.val ((field.move w,d),a)).val
  inducingParam : ∃ ψ, aClassOf ψ = p.residual.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (D.factors.ψ₀.val ((field₀.move w,d),a)).val
  residualParam : ∃ ψ, aClassOf ψ = τ.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (D.φτ.val (fieldτ.move w,d)).val
  oddGood : Odd D.b → B.C.goodType (B.P x).group (p.gl j) →
    ∃ l : (B.P τ).I, HEq D.eτ (some l) ∧ ∀ w d a,
      Matrix.trace ((B.block τ.G τ.field_eq ((B.P τ).block l)).val ((w,d),a)).val =
        Matrix.trace (D.factors.δ.val (fieldτ.move w,d)).val
  oddOther : Odd D.b → ¬ B.C.goodType (B.P x).group (p.gl j) → D.eτ = none

/-- The inducing key has good parity. The labels used in `X` are faithful on
Weil classes. The tensor presentation and character values are specified for
every occurrence, including repeated blocks. -/
structure StarCaseRealization {W : Type w} (X : StarCaseData.{u,g,r,i,o,w} W)
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    (T : StarKeyData X.D B p) where
  good : (B.P p.residual).bad = 0
  basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.D.factors.F X.D.factors.E)
  gl : matrixConstituents X.D.factors.ρ = {basis X.block}
  dimGL : X.dim X.block = X.D.factors.h.val
  label : (B.P p.residual).I → W
  block : ∀ j, WeilArthurBlock X.D.factors.F X.D.factors.E
    ⟨_, B.C.lPos ((B.P p.residual).block j)⟩ ⟨_, B.C.arthurPos ((B.P p.residual).block j)⟩
  identifies : ∀ j w d a,
    Matrix.trace ((B.block p.residual.G p.residual.field_eq ((B.P p.residual).block j)).val
      ((w,d),a)).val = Matrix.trace ((block j).A.val ((T.field₀.move w,d),a)).val
  trivialDeligne : ∀ j d, (block j).φ.val (1,d) = 1
  dual : ∀ j, IsConjugateSelfDual (match X.D.factors.lift with
    | none => ConjugationData.untwisted _
    | some s => s.weilData) (wdWeil (artinNorm X.D.factors.F X.D.factors.E) (block j).φ)
  weil : ∀ j, basis (label j) = (block j).base
  dim : ∀ j, X.dim (label j) = B.C.lDim ((B.P p.residual).block j)
  blocks : X.φ₀ = ofFamily label (fun j => B.C.arthurDim ((B.P p.residual).block j))
  values : ∀ j, X.p₀ (label j) (B.C.arthurDim ((B.P p.residual).block j)) =
    B.sign p.residual T.inducingOcc (e j)
  parity : ∀ l, (X.block, l) ∈ X.φ₀ →
    (B.C.goodType (B.P x).group (p.gl T.j) ↔ (Even l ↔ Even X.D.b))

namespace StarCaseRealization
variable {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W}
    {p : B.Presentation x} {T : StarKeyData X.D B p} (R : StarCaseRealization X T)

include R in
theorem length_pos {z : W × ℕ} (hz : z ∈ X.φ₀) : 0 < z.2 := by
  rw [R.blocks, ofFamily] at hz
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
  exact B.C.arthurPos _

include R in
theorem dim_pos {z : W × ℕ} (hz : z ∈ X.φ₀) : 0 < X.dim z.1 := by
  rw [R.blocks, ofFamily] at hz
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
  exact (R.dim j).symm ▸ B.C.lPos _

end StarCaseRealization

/-- A good-parity case at the indicated ambient and inducing occurrences.
This records the parameter and pairing identifications only. -/
def StarCaseAt {W : Type w} (X : StarCaseData.{u,g,r,i,o,w} W)
    (B : PacketTable.{t,v,k,i,g,r,o} K) {x : Key K} (p : B.Presentation x)
    (a : (B.packet x).Occ) (d : (B.packet p.residual).Occ) : Prop :=
  ∃ T : StarKeyData X.D B p, T.ambientOcc = a ∧ T.inducingOcc = d ∧
    Nonempty (StarCaseRealization X T)

end Langlands.Endoscopy.CoTempered
