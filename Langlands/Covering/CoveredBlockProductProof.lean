import Langlands.Covering.GlobalMetaplecticTensorProductStatements
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Takeda's ordered block product

The product of the rational–power block subgroups is multiplicative under the cross-block
commutation hypothesis. It is surjective in positive rank when the covering map is surjective.
-/

noncomputable section

universe u v

open Langlands.Global
open Langlands.GeneralLinear (BlockShape)
open Langlands.Automorphic (blockShapeSingleEmbedding)
open scoped Function

namespace Langlands.Covering.GenuineAutomorphic

private theorem commute_of_mem_sup {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    {A D : Subgroup G} {x : G} {y : G'} (hx : x ∈ A ⊔ D)
    (hA : ∀ a ∈ A, Commute (f a) y) (hD : ∀ a ∈ D, Commute (f a) y) :
    Commute (f x) y := by
  have h : A ⊔ D ≤ (Subgroup.centralizer {y}).comap f :=
    sup_le (fun a ha => Subgroup.mem_centralizer_singleton_iff.mpr (hA a ha).eq)
      (fun a ha => Subgroup.mem_centralizer_singleton_iff.mpr (hD a ha).eq)
  exact Subgroup.mem_centralizer_singleton_iff.mp (h hx)

private theorem noncommProd_univ_fin_eq_list {k : ℕ} {G : Type*} [Monoid G] (f : Fin k → G)
    (h : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (Commute on f)) :
    Finset.univ.noncommProd f h = (List.ofFn f).prod := by
  rw [List.ofFn_eq_map]
  calc
    _ = (List.finRange k).toFinset.noncommProd f
          (by simpa only [List.toFinset_finRange] using h) :=
      Finset.noncommProd_congr (List.toFinset_finRange k).symm (fun _ _ => rfl) h
    _ = _ := Finset.noncommProd_toFinset _ _ _ (List.nodup_finRange k)

/-- The ordered product of the single-coordinate tuples is the tuple itself. -/
theorem ordered_prod_mulSingle {k : ℕ} {G : Fin k → Type*} [∀ i, Monoid (G i)] (g : ∀ i, G i) :
    (List.ofFn fun i => Pi.mulSingle i (g i)).prod = g := by
  exact (noncommProd_univ_fin_eq_list (fun i => Pi.mulSingle i (g i))
    (fun i _ j _ _ => Pi.mulSingle_apply_commute g i j)).symm.trans
      (Finset.noncommProd_mulSingle g)

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}

private def blockInclusion (i : Fin B.length) :
    coveredBlockRationalPowerSubgroup p B n s hs i →* coveredLevi p B :=
  (coveredBlock p B i).subtype.comp (coveredBlockRationalPowerSubgroup p B n s hs i).subtype

private theorem blockInclusion_commute (hcomm : HasPowerBlockCommutation p B n) :
    Pairwise fun i j : Fin B.length =>
      ∀ (x : coveredBlockRationalPowerSubgroup p B n s hs i)
        (y : coveredBlockRationalPowerSubgroup p B n s hs j),
        Commute (blockInclusion i x) (blockInclusion j y) := by
  intro i j hij x y
  refine commute_of_mem_sup (coveredBlock p B i).subtype x.property ?_
    (fun a ha => hcomm i j hij a ha y)
  rintro _ ⟨γ, rfl⟩
  apply Commute.symm
  refine commute_of_mem_sup (coveredBlock p B j).subtype y.property ?_
    (fun a ha => hcomm j i hij.symm a ha (coveredBlockRationalLift p B s hs i γ))
  rintro _ ⟨δ, rfl⟩
  apply (coveredLevi p B).subtype_injective
  change Commute (s (blockShapeSingleEmbedding B K j δ)) (s (blockShapeSingleEmbedding B K i γ))
  have h := Pi.mulSingle_commute (f := fun k => RationalGL K (B.size k)) hij.symm δ γ
  exact (h.map (B.leviEmbedding K)).map s

private def blockProductHom (hcomm : HasPowerBlockCommutation p B n) :
    (∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) →* coveredLevi p B :=
  MonoidHom.noncommPiCoprod blockInclusion (blockInclusion_commute hcomm)

private theorem blockProductHom_apply (hcomm : HasPowerBlockCommutation p B n)
    (h : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) :
    blockProductHom hcomm h = (coveredBlockProduct p B n s hs h : coveredLevi p B) := by
  rw [blockProductHom, MonoidHom.noncommPiCoprod_apply, noncommProd_univ_fin_eq_list,
    coe_coveredBlockProduct]
  rfl

omit [TopologicalSpace E] in
private theorem exists_block_power_lift (hp : Function.Surjective p) (i : Fin B.length)
    (g : AdelicGL K (B.size i)) (hg : Matrix.GeneralLinearGroup.det g ∈ (powMonoidHom n).range) :
    ∃ x : coveredBlockPowerSubgroup p B n i, coveredBlockProjection p B i x = g := by
  obtain ⟨e, he⟩ := hp (blockShapeSingleEmbedding B (Adeles K) i g)
  have heM : e ∈ coveredLevi p B := by
    rw [mem_coveredLevi_iff, he]
    exact ⟨Pi.mulSingle i g, rfl⟩
  let m : coveredLevi p B := ⟨e, heM⟩
  let x : coveredBlock p B i := ⟨m, (mem_coveredBlock_iff m).mpr ⟨g, he.symm⟩⟩
  have hx : coveredBlockProjection p B i x = g :=
    blockShapeSingleEmbedding_injective B (Adeles K) i
      ((blockShapeSingleEmbedding_coveredBlockProjection x).trans he)
  refine ⟨⟨x, ?_⟩, hx⟩
  change Matrix.GeneralLinearGroup.det (coveredBlockProjection p B i x) ∈ (powMonoidHom n).range
  rwa [hx]

/-- The ordered multiplication map in Takeda's (3.10) is multiplicative and, in positive rank
with surjective covering projection, surjective. -/
theorem coveredBlockProduct_mul_surjective : CoveredBlockProductStatement.{u, v} := by
  intro K _ _ r E _ _ p B n s hs hcomm
  let F := blockProductHom (s := s) (hs := hs) hcomm
  have hF (h : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) :
      F h = (coveredBlockProduct p B n s hs h : coveredLevi p B) :=
    blockProductHom_apply hcomm h
  constructor
  · intro h h'
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, hF] using map_mul F h h'
  · intro hr hp
    have hgen : coveredLeviRationalPowerSubgroup p B n s hs ≤ F.range := by
      refine sup_le ?_ ?_
      · rintro _ ⟨γ, rfl⟩
        let g := (B.leviEquiv K).symm γ
        let y : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i := fun i =>
          ⟨coveredBlockRationalLift p B s hs i (g i),
            le_sup_left (a := (coveredBlockRationalLift p B s hs i).range) ⟨g i, rfl⟩⟩
        refine ⟨y, ?_⟩
        rw [hF, coe_coveredBlockProduct]
        let L := (coveredLeviRationalLift p B s hs).comp (B.leviEquiv K).toMonoidHom
        change (List.ofFn (L ∘ fun i => Pi.mulSingle i (g i))).prod = _
        rw [← List.map_ofFn, ← map_list_prod L, ordered_prod_mulSingle]
        exact congrArg (coveredLeviRationalLift p B s hs) ((B.leviEquiv K).apply_symm_apply γ)
      · intro x hx
        have hg := (mem_coveredLeviPowerSubgroup_iff x).mp hx
        choose y hy using fun i => exists_block_power_lift hp i (coveredLeviCoordinates p B x i) (hg i)
        let a : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i := fun i =>
          ⟨y i, le_sup_right (b := coveredBlockPowerSubgroup p B n i) (y i).property⟩
        have hcoords : coveredLeviCoordinates p B (F a) = coveredLeviCoordinates p B x := by
          rw [hF, coe_coveredBlockProduct, map_list_prod, List.map_ofFn]
          change (List.ofFn fun i => coveredLeviCoordinates p B ((y i : coveredBlock p B i) :
            coveredLevi p B)).prod = _
          simp only [coveredLeviCoordinates_coveredBlock, hy, ordered_prod_mulSingle]
        let z := x * (F a)⁻¹
        have hz : coveredLeviCoordinates p B z = 1 := by
          dsimp only [z]
          rw [map_mul, map_inv, hcoords, mul_inv_cancel]
        let i := B.coordinateBlock ⟨0, hr⟩
        let w : coveredBlock p B i := ⟨z, ⟨1, by rw [map_one]; exact hz.symm⟩⟩
        have hw : w ∈ coveredBlockPowerSubgroup p B n i := by
          have hwi : coveredBlockProjection p B i w = 1 := congrFun hz i
          change Matrix.GeneralLinearGroup.det (coveredBlockProjection p B i w) ∈
            (powMonoidHom (α := Ideles K) n).range
          rw [hwi, map_one]
          exact one_mem _
        let b : coveredBlockRationalPowerSubgroup p B n s hs i :=
          ⟨w, le_sup_right (b := coveredBlockPowerSubgroup p B n i) hw⟩
        have hzF : z ∈ F.range := by
          refine ⟨Pi.mulSingle i b, ?_⟩
          change F (Pi.mulSingle i b) = blockInclusion i b
          simp only [F, blockProductHom, MonoidHom.noncommPiCoprod_mulSingle]
        simpa only [z, inv_mul_cancel_right] using
          F.range.mul_mem hzF (show F a ∈ F.range from ⟨a, rfl⟩)
    intro x
    obtain ⟨y, hy⟩ := hgen x.property
    exact ⟨y, Subtype.ext ((hF y).symm.trans hy)⟩

end Langlands.Covering.GenuineAutomorphic
