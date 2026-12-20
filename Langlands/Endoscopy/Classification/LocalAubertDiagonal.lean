import Langlands.Endoscopy.Classification.LocalBlockTwist
import Langlands.Endoscopy.Parameter.WeilTrace

/-! # The infinitesimal sign of a presented local parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Parameter.DualPairs
open Langlands.VirtualRepresentation.Weil
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v w i g r o l a
variable {W : Type u} [Group W] [TopologicalSpace W]
    {V : Type l} [Group V] [TopologicalSpace V] {n : ℕ}

/-- Express a representative on the second Weil group without changing the two
special linear factors. Only the inverse Weil map has to be continuous. -/
def transportARep (e : W ≃* V) (hc : Continuous e.symm) (P : ARep nonarchimedean W n) :
    ARep nonarchimedean V n := by
  let f : ASource nonarchimedean V →* ASource nonarchimedean W :=
    (e.symm.toMonoidHom.prodMap (MonoidHom.id SL₂)).prodMap (MonoidHom.id SL₂)
  refine ⟨P.val.comp f, ⟨fun w => P.property.1.1 (e.symm w),
    P.property.1.2.1.comp hc, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨p,hp⟩ := P.property.1.2.2 i j
    refine ⟨p,fun d a => ?_⟩
    change (P.val ((e.symm 1,d),a)).val i j = _
    rw [map_one]
    exact hp d a
  · change IsCompact (closure (Set.range (aWeil P.val ∘ e.symm)))
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact P.property.2

/-- Transport a full Arthur class to common Weil coordinates. -/
def transportAClass (e : W ≃* V) (hc : Continuous e.symm) :
    AClass nonarchimedean W n → AClass nonarchimedean V n :=
  Quotient.map (transportARep e hc) (by
    rintro P Q ⟨g,h⟩
    exact ⟨g,fun z => h ((e.symm z.1.1,z.1.2),z.2)⟩)

theorem transportAClass_swap (e : W ≃* V) (hc : Continuous e.symm)
    (P : AClass nonarchimedean W n) :
    transportAClass e hc (swapClass P) = swapClass (transportAClass e hc P) :=
  Quotient.inductionOn P fun _ => rfl

variable [IsTopologicalGroup V]

/-- Jordan–Hölder multiset of the common diagonal for an arbitrary Weil norm. -/
def diagonalClasses (ν : WeilNorm V) : AClass nonarchimedean V n →
    Multiset (IrreducibleBasis.{l,0} V) :=
  Quotient.lift (fun A => matrixConstituents (diagonalWeil A ν)) (by
    rintro A B ⟨g,hg⟩
    exact diagonalWeil_constituents_congr _ A B g hg)

theorem diagonalClasses_swap (ν : WeilNorm V) (P : AClass nonarchimedean V n) :
    diagonalClasses ν (swapClass P) = diagonalClasses ν P :=
  Quotient.inductionOn P fun _ => rfl

namespace PacketTable.BlockModels
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.BlockModels ρ)
    (ν : WeilNorm V) (x : Key K) (hc : Continuous (M.weil x.G x.field_eq).symm)

/-- The table input in the Weil coordinates used for the blocks. -/
def parameter : AClass nonarchimedean V x.G.degree :=
  transportAClass (M.weil x.G x.field_eq) hc x.ψ.val

/-- Read every infinitesimal constituent from the full packet presentation. -/
theorem constituents (hp : B.Presents x) : diagonalClasses ν (M.parameter x hc) =
    (B.P x).blocks.bind (fun b => matrixConstituents (diagonalWeil (ρ b) ν)) := by
  obtain ⟨P,hP,ht⟩ := hp.1
  unfold parameter
  rw [← hP]
  apply diagonalWeil_constituents_of_trace ν (transportARep (M.weil x.G x.field_eq) hc P)
  intro w
  let d := ν.diagonal w
  refine (ht (((M.weil x.G x.field_eq).symm w,d),d)).trans ?_
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => M.trace x.G x.field_eq b w d d)

/-- Read the same constituents on the original tempered row. -/
theorem constituents_original (d : B.Swap x) (hp : B.Presents x) :
    diagonalClasses ν (M.parameter d.original hc) =
      (B.P x).blocks.bind (fun b => matrixConstituents (diagonalWeil (ρ b) ν)) := by
  rw [← M.constituents ν x hc hp]
  unfold parameter
  rw [← d.swapped, transportAClass_swap, diagonalClasses_swap]

/-- The sign from the infinitesimal parameter on a given row. -/
def diagonalSign (D : IrreducibleBasis.{l,0} V ≃ IrreducibleBasis.{l,0} V) : ℂ :=
  (-1 : ℂ) ^ pairCount D (diagonalClasses ν (M.parameter x hc))

theorem diagonalSign_original (d : B.Swap x)
    (D : IrreducibleBasis.{l,0} V ≃ IrreducibleBasis.{l,0} V) :
    M.diagonalSign ν d.original hc D = M.diagonalSign ν x hc D := by
  unfold diagonalSign parameter
  rw [← d.swapped, transportAClass_swap, diagonalClasses_swap]

end PacketTable.BlockModels

namespace PacketTable.OrdinaryCatalog
variable [IsTopologicalGroup W] {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none}
    (M : B.OrdinaryCatalog) (ν : WeilNorm W) (x : Key (W := W) none)

omit [IsTopologicalGroup W] in
theorem continuous_weil : Continuous (M.models.weil x.G x.field_eq).symm := by
  obtain ⟨G,h,ψ⟩ := x
  cases G with
  | unitary => cases h
  | _ => exact continuous_id

/-- Ordinary duality gives the sign of the original tempered parameter. -/
theorem beta_original (d : B.Swap x) (hp : B.Presents x) :
    (M.blocks ν).data.beta (B.P x).blocks =
      M.models.diagonalSign ν d.original (M.continuous_weil x) dualBasisEquiv := by
  rw [BlockModels.diagonalSign, M.models.constituents_original ν x (M.continuous_weil x) d hp]
  rfl

end PacketTable.OrdinaryCatalog

namespace PacketTable.BlockModels
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {q : Quadratic W}
    {B : PacketTable.{u,v,w,i,g,r,o} (some q)} (R : ECR.WeilCatalog B.C s)
    (M : B.BlockModels (fun b => (R.realize b).out))
    (x : Key (some q)) (hc : Continuous (M.weil x.G x.field_eq).symm)

/-- The full multiset on the quadratic Weil subgroup, using the Artin norm. -/
theorem quadratic_constituents (hp : B.Presents x) :
    infinitesimalClasses (M.parameter x hc) = (B.P x).blocks.bind R.classes := by
  refine (M.constituents (artinNorm F E) x hc hp).trans ?_
  apply congrArg ((B.P x).blocks.bind)
  funext b
  change infinitesimalClasses (Quotient.mk _ (R.realize b).out) =
    infinitesimalClasses (R.realize b)
  rw [Quotient.out_eq]

/-- Conjugate duality gives the sign of the original tempered parameter. -/
theorem quadratic_beta_original (d : B.Swap x) (hp : B.Presents x) :
    (InfinitesimalData.ofQuadratic R).beta (B.P x).blocks =
      M.diagonalSign (artinNorm F E) d.original hc s.conjugateDual := by
  rw [diagonalSign_original _ _ _ _ d]
  change _ = (-1 : ℂ) ^ pairCount s.conjugateDual (infinitesimalClasses (M.parameter x hc))
  rw [quadratic_constituents R M x hc hp]
  rfl

end PacketTable.BlockModels
end Langlands.Endoscopy.Classification
