import Langlands.Endoscopy.Classification.DegreeFiveMixed

/-! # Isolated rows at the first mixed degrees -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Index Parameter Parameter.LocalKind CoTempered.PacketCoordinates
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- Duality of the models on the chosen half of the paired remainder. -/
def PairedModels : Prop :=
  ∀ b ∈ (B.P x).bad, DualModels (familyConj x.G) (B.block x.G x.field_eq b).val
    (B.block x.G x.field_eq (B.C.dualConj b)).val

variable {B x}

theorem TensorCatalog.pairedModels {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.TensorCatalog ρ) (x : Key K) :
    B.PairedModels x := fun b _ => M.dual x.G x.field_eq b

/-- No proper Levi presentation, including ones without a self-duality constraint. -/
theorem DistinctGood.noProper (h : B.DistinctGood x) : IsEmpty (B.ProperInduction x) := by
  refine ⟨fun p => ?_⟩
  let j : Fin p.t := ⟨0,p.positive⟩
  have hmem : p.gl j ∈ (B.P x).blocks := by
    rw [p.blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)))))
  have hg : B.C.goodType (B.P x).group (p.gl j) := by
    simp only [ECR.Parameter.blocks, ECR.Catalog.expand, h.1, Multiset.map_zero,
      zero_add, add_zero] at hmem
    obtain ⟨k,_,hk⟩ := Multiset.mem_map.mp hmem
    rw [← hk]
    exact (B.P x).good k
  let s : {j // B.C.goodType (B.P x).group (p.gl j)} := ⟨j,hg⟩
  have he := p.places.injective (h.2 ((p.inserts s true).trans (p.inserts s false).symm))
  exact (by decide : true ≠ false) (congrArg Prod.snd (Sum.inr.inj he))

/-- In the non-tempered range the converse uses closure under pair removal. -/
theorem PairRemoval.distinctGood_iff (remove : B.PairRemoval x) (hp : B.Presents x)
    (ht : ¬ x.G.Tempered x.ψ) : B.DistinctGood x ↔ IsEmpty (B.ProperInduction x) := by
  refine ⟨DistinctGood.noProper, fun hempty => ?_⟩
  by_contra hn
  obtain ⟨p,_⟩ := remove.proper hp ht hn
  exact @IsEmpty.false _ hempty p

/-- With distinct good blocks even the indexing of the residual places is forced. -/
theorem DistinctGood.eq_whole (h : B.DistinctGood x) (p : B.Presentation x) :
    p = Presentation.whole B x := by
  have ht : p.t = 0 := Nat.eq_zero_of_not_pos fun hp => @IsEmpty.false _ h.noProper (p.proper hp)
  have hr := p.empty ht
  rcases p with ⟨y,same,t,gl,sd,bal,bd,empty,blocks,places,keeps,inserts⟩
  change t = 0 at ht
  change y = x at hr
  subst t y
  have he : gl = Fin.elim0 := funext fun j => Fin.elim0 j
  subst gl
  have hp : places = (Presentation.whole B x).places := by
    apply Equiv.ext
    rintro (k | ⟨j,_⟩)
    · exact h.2 (keeps k)
    · exact Fin.elim0 j.val
  subst places
  rfl

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (G : Index (Quadratic W))

/-- Auxiliary isolation may use exactly the earlier inputs of the mixed step. -/
def IsolatedInput : Prop :=
  (L.claims C).SmallerPackets G → C.restricted G →
    (∀ ψ, G.Tempered ψ → L.Relations G ψ) → (L.claims C).CoRelations G →
      ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → (L.ops G.extension).IsolatedRow (G.key ψ)

variable {G} {ψ : G.Param}

theorem mixed_globalCase (hd : G.degree ≤ 5) (ht : ¬ G.Tempered ψ) (hc : ¬ G.CoTempered ψ)
    (dual : (L.table G.extension).PairedModels (G.key ψ)) : L.GlobalCase G ψ := by
  refine ⟨?_, ht, (L.table G.extension).mixed_distinctGood (G.key ψ)
    (L.presents _ _) ht hc hd dual⟩
  by_contra! hn
  exact ht (Index.small_parameters (by omega : G.degree ≤ 1) ψ).1

theorem mixedRow_iff_isolated (hd : G.degree ≤ 5) (ht : ¬ G.Tempered ψ)
    (hc : ¬ G.CoTempered ψ) (dual : (L.table G.extension).PairedModels (G.key ψ)) :
    L.MixedRow G ψ ↔ (L.ops G.extension).IsolatedRow (G.key ψ) := by
  have good := (L.mixed_globalCase hd ht hc dual).2.2
  exact ⟨fun h => h.1 good, fun h => ⟨fun _ => h, fun hn => (hn good).elim⟩⟩

theorem mixedInput_iff_isolated (hd : G.degree ≤ 5)
    (dual : ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ →
      (L.table G.extension).PairedModels (G.key ψ)) :
    L.MixedInput C G ↔ L.IsolatedInput C G := by
  constructor
  · intro h sm res temp co ψ ht hc
    exact (L.mixedRow_iff_isolated hd ht hc (dual ψ ht hc)).mp (h sm res temp co ψ ht hc)
  · intro h sm res temp co ψ ht hc
    exact (L.mixedRow_iff_isolated hd ht hc (dual ψ ht hc)).mpr (h sm res temp co ψ ht hc)

theorem mixedPlane_globalCase (dual : (L.table none).PairedModels ((oddSO 2).key (mixedPlane W))) :
    L.GlobalCase (oddSO 2) (mixedPlane W) :=
  L.mixed_globalCase (by change 4 ≤ 5; decide) (mixedPlane_not_tempered W) (mixedPlane_not_coTempered W) dual

end LocalSystem
end Langlands.Endoscopy.Classification
