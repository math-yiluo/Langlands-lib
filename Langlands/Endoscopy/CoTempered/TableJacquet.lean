import Langlands.Endoscopy.CoTempered.TableSpectrum
import Langlands.Endoscopy.CoTempered.FirstDerivative
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # Jacquet operators of a packet table counting actual multiplicities

For a group of the table and a general linear factor of rank `n`, a `TableLevi` is a parabolic
`P = M ⋉ U` of its group of points whose Levi factor is identified with `GL_n(E)` times the
group of another index of the table. The Jacquet operators of the table spectrum are actual
when their coefficients are the Jordan–Hölder multiplicities of `ρ|det|^{(d-1)/2} ⊠ τ` in the
normalized Jacquet modules along these parabolics (Definition C.2.1 of AGIKMS).
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
open scoped Classical

universe t v k i g r o w u

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

/-- The group of points of a locally profinite group is nonarchimedean (van Dantzig). -/
theorem LocalGroup.isNonarchimedean (L : LocalGroup.{g}) : NonarchimedeanGroup L.X where
  is_nonarchimedean := by
    intro U hU
    obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig L.X).mp
      Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩

/-- A parabolic `P = M ⋉ U` of the group of `H` with Levi factor identified with
`GL_n(E) × G_{H'}`, where `G_{H'}` is the group of `H'`. -/
structure TableLevi (B : PacketTable.{t,v,k,i,g,r,o} K) (E : Type u) [Field E]
    [TopologicalSpace E] (H H' : B.C.G) (n : ℕ) where
  P : Subgroup (B.Y.group H).X
  M : Subgroup (B.Y.group H).X
  U : Subgroup (B.Y.group H).X
  decomp : IsSemidirectDecomposition P M U
  closed : IsClosed (U : Set (B.Y.group H).X)
  equiv : M ≃ₜ* (GeneralLinear n E × (B.Y.group H').X)

namespace TableLevi
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ}

/-- `ρ ⊠ τ` has Jordan–Hölder multiplicity `m` in the normalized Jacquet module of `π` along
the parabolic. -/
def Multiplicity (L : TableLevi B E H H' n) (π : SmoothRep.{0,g,r} ℂ (B.Y.group H).X)
    (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) (τ : SmoothRep.{0,g,r} ℂ (B.Y.group H').X)
    (m : ℕ) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  let J := (normalizedJacquetFunctor L.U L.M L.closed L.decomp.levi_le_normalizer).obj π
  let T := (Representation.tprod (ρ.representation.comp (MonoidHom.fst _ (B.Y.group H').X))
    (τ.representation.comp (MonoidHom.snd (GeneralLinear n E) _))).comp L.equiv.toMonoidHom
  HasJordanHolderMultiplicity J.obj (Rep.of T) m

end TableLevi

/-- Jacquet data on a packet table: for each index `H`, rank `n` and index `H'`, possibly a
parabolic of the group of `H` with Levi `GL_n(E) × G_{H'}`; the rank of the general linear
group attached to each class of `W`; and the models `ρ|det|^{(d-1)/2}` of the segment
factors. -/
structure TableJacquetData (B : PacketTable.{t,v,k,i,g,r,o} K) (E : Type u) [Field E]
    [TopologicalSpace E] (W : Type w) where
  levi : ∀ (H : B.C.G) (n : ℕ) (H' : B.C.G), Option (TableLevi B E H H' n)
  rank : W → ℕ
  seg : ∀ ρ : W, ℕ → SmoothRep.{0,u,r} ℂ (GeneralLinear (rank ρ) E)

namespace TableJacquetData
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W)

/-- The multiplicity of `seg ρ d ⊠ τ'` in the Jacquet module of `π` for ambient labels
`u = (H, π)` and `u' = (H', τ')`, along the parabolic of `levi`; zero when there is none. -/
def Count (ρ : W) (d : ℕ) (u u' : TableIrr B) (m : ℕ) : Prop :=
  match D.levi u.1 (D.rank ρ) u'.1 with
  | none => m = 0
  | some L => L.Multiplicity ((B.Y.group u.1).model u.2) (D.seg ρ d)
      ((B.Y.group u'.1).model u'.2) m

/-- The Jacquet operators count actual multiplicities: the coefficient of `u'` in
`jac ρ d (single u 1)` is the multiplicity `Count ρ d u u'`. -/
def Actual (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  ∀ ρ d (u u' : TableIrr B), D.Count ρ d u u' (jac ρ d (Finsupp.single u 1) u')

/-- The segment models are the twists `ρ₀|det|^{(d-1)/2}` of unitarizable irreducible
supercuspidal representations attached to the classes, for the absolute value of `T`. -/
def SegAttached (T : LocalFieldData E)
    (attached : W → ∀ n, SmoothRep.{0,u,r} ℂ (GeneralLinear n E) → Prop) : Prop :=
  ∀ ρ d, ∃ ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear (D.rank ρ) E), ρ₀.IsIrreducible ∧
    GeneralLinear.IsSupercuspidal ρ₀.representation ∧ IsUnitarizable ρ₀.representation ∧
    attached ρ (D.rank ρ) ρ₀ ∧
    IsDetTwist T (D.seg ρ d).representation ρ₀.representation (((d : ℝ) - 1) / 2)

end TableJacquetData

end Langlands.Endoscopy.CoTempered
