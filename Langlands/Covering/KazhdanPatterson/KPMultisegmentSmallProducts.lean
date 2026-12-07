import Langlands.Covering.KazhdanPatterson.KPMultisegmentSelectedProducts
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof
import Langlands.Covering.KazhdanPatterson.KPInducedProduct
import Langlands.Representation.Filtration.ExactFunctorIrreducibility

/-! # Irreducibility of empty and one-factor products -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open CuspidalSupport.LeviAdmissibility (oneBlock)
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- For the full root set, normalized induction transports the inducing object
along the whole-Levi identification. -/
noncomputable def kpNormalizedInductionOneBlockIso {r : ℕ} {B : BlockShape r}
    (hroot : kpRootShape r Finset.univ = B)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B) :
    letI := (D r).topology
    SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r))
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).obj ≅
    SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) Finset.univ hroot) τ.obj := by
  letI := (D r).topology
  exact kpNormalizedInductionShapeIso (𝒢 r) (D r) hn ε Finset.univ hroot τ ≪≫
    kpLeviInduction_identityIso (𝒢 r) (D r) hn Finset.univ
      (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) Finset.univ hroot) τ.obj)

/-- A product along a one-block shape is irreducible since its inducing tensor product is
irreducible and the Levi is the entire group. -/
theorem IsKPInducedProduct.isIrreducible_of_length_eq_one
    {r : ℕ} {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (hX : IsKPInducedProduct hn hA K H c D ε B hB π ω X) (hlen : B.length = 1) :
    letI := (D r).topology; X.obj.IsIrreducible := by
  let i : Fin B.length := ⟨0, hB⟩
  have hi (j : Fin B.length) : j = i := Fin.ext (by have := j.isLt; omega)
  have hsize : B.size i = r :=
    (Fintype.sum_eq_single (f := B.size) i fun j hj => absurd (hi j) hj).symm.trans B.sum_eq
  have hr : 0 < r := hsize ▸ B.positive i
  have hshape : oneBlock r hr = B :=
    BlockShape.ext_of_size hlen.symm fun j =>
      hsize.symm.trans (congrArg B.size (hi _).symm)
  have hroot := (kpRootShape_univ_eq_oneBlockShape r hr).trans hshape
  let _ := (D r).topology
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hX
  let W := kpWholeLeviEquiv (𝒢 r) (D r)
  let L := kpShapeLeviEquiv (𝒢 r) (D r) Finset.univ hroot
  have hirr : (SmoothRep.pullback L τ.obj).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff τ.obj.representation L).mpr hτ.1
  let Y := (kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ
  have hInd : Y.obj.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff Y.obj.representation W).mp
      (SmoothRep.isIrreducible_of_iso
        (kpNormalizedInductionOneBlockIso (hn := hn) hroot τ).symm hirr)
  exact SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso e) hInd

namespace KPMultisegmentOrdering

/-- An ordered product along an empty or single-segment enumeration is irreducible. -/
theorem IsProductOf.isIrreducible_of_length_le_one
    {r : ℕ} {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {R : KPSegmentRepresentationChoice hn hA K H c D ε}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (hX : d.IsProductOf R ω X) (hlen : d.length ≤ 1) :
    letI := (D r).topology; X.obj.IsIrreducible := by
  let _ := (D r).topology
  rcases hX with ⟨hd, π, _, m, τ, hτ, ⟨e⟩⟩ | ⟨_, hX, _⟩
  · have hprod : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω X :=
      ⟨m, τ, hτ, ⟨e.symm⟩⟩
    exact hprod.isIrreducible_of_length_eq_one (by change d.length = 1; omega)
  · exact ExactFunctorIrreducibility.isIrreducible_of_finrank_eq_one _
      (Module.rank_eq_one_iff_finrank_eq_one.mp hX)

/-- At rank zero an ordered product is irreducible, since the total degree precludes any
segment of positive degree. -/
theorem IsProductOf.isIrreducible_of_rank_zero
    {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε 0}
    {R : KPSegmentRepresentationChoice hn hA K H c D ε}
    {ω : Subgroup.center (𝒢 0).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} (𝒢 0) (D 0).topology ε}
    (hX : d.IsProductOf R ω X) :
    letI := (D 0).topology; X.obj.IsIrreducible := by
  apply hX.isIrreducible_of_length_le_one
  suffices d.length = 0 by omega
  by_contra hne
  let i : Fin d.length := ⟨0, Nat.pos_of_ne_zero hne⟩
  have hle : (d.segments i).val.degree ≤ ∑ j, (d.segments j).val.degree :=
    Finset.single_le_sum (f := fun j => (d.segments j).val.degree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [d.degree_sum] at hle
  exact (not_le_of_gt (d.segments i).val.degree_pos) hle

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
