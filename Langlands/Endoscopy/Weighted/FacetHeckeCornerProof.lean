import Langlands.Endoscopy.Weighted.FacetHeckeRealization
import Langlands.Endoscopy.Weighted.FacetHeckeCornerReduction
import Langlands.Endoscopy.Weighted.FacetHeckeWallParam
import Langlands.Endoscopy.Weighted.FacetHeckeDescent
import Langlands.Endoscopy.Weighted.FacetAlcoveTopology
import Langlands.Endoscopy.Weighted.FacetIwahoriIndexProof

/-! # The Iwahori–Hecke algebra of the full alcove fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.Hecke HarishChandraSchwartz
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ c : ToralPoint D ℚ} {N : ℕ}

/-- The contribution of a wall to the index is invariant under lifted motions. -/
theorem Chart.Lifts.wallParam_image {C : Chart R P} {n : t.iwahoriWeyl v₀}
    {g : rationalPoints C.G} (hg : C.Lifts t n g) (ht : C.Realizes t) (f : C.Coordinates)
    {H} (hH : t.IsWall H) : t.wallParam (n.val '' H) = t.wallParam H := by
  obtain ⟨a, b, he, ⟨v, hv, _⟩, _⟩ := id hH
  have hvp : t.Position v := (show v ∈ t.rootLevel a b from he ▸ hv).1
  obtain ⟨σ, hσ⟩ := Chart.Lifts.sends (n := n) hg ht f hvp
  refine Transport.wallParam_image ?_ hH (Chart.Lifts.isWall_image (n := n) hg ht f hH) hv σ hσ
  intro j hj x y hx hy
  obtain ⟨l, hl, heq⟩ := ht.exists_direction_sub hx hy
  exact sub_eq_zero.mp ((heq j).symm.trans (hj.2 l hl))

/-- The panel subgroup of a simple reflection consists precisely of the base
alcove fixer and the double coset of any lift of the reflection. -/
theorem Inherited.reflection_subgroup (hB : IwahoriBruhatStatement.{i,x,y,r,u,w})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hc : t.Regular c) (hcl : t.InClosure v₀ c) (Y : Inherited t S W v₀ e P)
    (s : t.iwahoriWeyl v₀) (hs : t.IsReflection c s) (g : rationalPoints Y.C.G)
    (hg : Y.C.Lifts t s g) : g ∉ Y.C.alcoveFixer t c ∧
      ∃ L : Subgroup (rationalPoints Y.C.G), (L : Set (rationalPoints Y.C.G)) =
        (Y.C.alcoveFixer t c : Set (rationalPoints Y.C.G)) ∪
          DoubleCoset.doubleCoset g (Y.C.alcoveFixer t c) (Y.C.alcoveFixer t c) := by
  let K := Y.C.alcoveFixer t c
  have hbr := hB hN hD he h₀ hc hcl Y
  obtain ⟨H, hH, hf⟩ := hs.2.2
  have hsep := Transport.IsReflection.crossing_eq he hc hs hH hf
  have hsc := Transport.regular_of_wall_image (wall_image_of_lifts hL hN hD he h₀ Y) s hc
  obtain ⟨L, hK, _, hfix⟩ := Y.realizes.exists_panelSubgroup h₀ hc hsc hsep
  refine ⟨?_, L, ?_⟩
  · intro h
    exact hs.ne_identity ((hbr g).unique
      ⟨g, hg, 1, K.one_mem, 1, K.one_mem, by simp⟩
      ⟨1, Y.C.one_lifts_one t, g, h, 1, K.one_mem, by simp⟩)
  · ext x
    rw [Set.mem_union, DoubleCoset.mem_doubleCoset]
    constructor
    · intro hx
      obtain ⟨m, ⟨z, hz, a, ha, b, hb, rfl⟩, _⟩ := hbr x
      have hzL := (L.mul_mem_cancel_left (hK ha)).mp ((L.mul_mem_cancel_right (hK hb)).mp hx)
      by_cases hm : m = 1
      · subst m
        exact Or.inl (K.mul_mem (K.mul_mem ha (Chart.Lifts.mem_alcoveFixer_of_one hz c)) hb)
      · have heq := Transport.eq_of_fixes_wall he m s hm hs.ne_identity hH
          ((hfix _ _ hz).mp hzL) hf
        subst m
        exact Or.inr ⟨a, ha, (g⁻¹ * z) * b, K.mul_mem (hz.inv_mul_mem_alcoveFixer hg c) hb,
          by group⟩
    · rintro (hx | ⟨a, ha, b, hb, rfl⟩)
      · exact hK hx
      · exact L.mul_mem (L.mul_mem (hK ha) ((hfix s g hg).mpr hf)) (hK hb)

/-- Reduction of the full convolution statement to the geometric lift,
Bruhat and index theorems. -/
theorem iwahoriHeckeCorner_of_formulas (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w})
    (hB : IwahoriBruhatStatement.{i,x,y,r,u,w}) (hI : IwahoriIndexStatement.{i,x,y,r,u,w}) :
    IwahoriHeckeCornerStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ c N hN hD he h₀ hc hcl Y
  let : TopologicalSpace (rationalPoints Y.C.G) := rationalPointTopology F Y.C.G.X
  let : IsTopologicalGroup (rationalPoints Y.C.G) := rationalPoint_isTopologicalGroup F Y.C.G
  let : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let : T2Space (rationalPoints Y.C.G) := rationalPoint_t2Space F Y.C.G
  let : MeasurableSpace (rationalPoints Y.C.G) := borel _
  let : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
  let U := Chart.compactOpenAlcoveFixer hN hD Y.words Y.realizes hc Y.f
  let K : OpenSubgroup (rationalPoints Y.C.G) := U.val
  have hK : IsCompact (K : Set (rationalPoints Y.C.G)) := U.property
  refine ⟨K, hK, rfl, ?_⟩
  intro ν hν
  have hw := Inherited.wall_image_of_lifts hL hN hD he h₀ Y
  have hfin : ∀ x y, t.Position x → t.Position y → (t.crossingWalls x y).Finite :=
    fun _ _ hx hy => Y.realizes.finite_separating_walls hx hy
  have hl (n : t.iwahoriWeyl v₀) : ∃ g, Y.C.Lifts t n g := by
    obtain ⟨g, _, hg⟩ := (hL hN hD he h₀ Y).1 n
    exact ⟨g, hg⟩
  have hpar (n : t.iwahoriWeyl v₀) (H) (hH : t.IsWall H) : t.wallParam (n.val '' H) =
      t.wallParam H := by
    obtain ⟨g, hg⟩ := hl n
    exact Chart.Lifts.wallParam_image (n := n) hg Y.realizes Y.f hH
  refine Transport.exists_heckeCornerEquiv K hK ν (t := t) (v₀ := v₀) (c₀ := c)
    (fun n g => Y.C.Lifts t n g) hl (Y.C.one_lifts_one t) ?_ ?_ ?_ ?_
    (Transport.param_mul_of_length_add hfin hw hc hpar)
    (Y.reflection_subgroup hB hL hN hD he h₀ hc hcl)
    (t.span_heckeBasis v₀ c ℂ (Transport.length_mul_zero hfin hw hc)
      (Transport.length_mul_reflection hfin hw hc)
      (Y.exists_right_descent_of_bruhat hB hL hN hD he h₀ hc hcl))
  · intro m n g h hg hh v hv
    exact (hh v hv).trans (hg _ (Transport.position_iwahoriWeyl n hv))
  · intro n g h hg hh
    exact (TestFunction.mem_doubleCosetSet K h g).mpr
      ⟨1, K.one_mem, h⁻¹ * g, hg.inv_mul_mem_alcoveFixer hh c, by group⟩
  · intro g
    simp only [TestFunction.mem_doubleCosetSet]
    exact hB hN hD he h₀ hc hcl Y g
  · intro n g hg
    rw [doubleCosetIndex, conjSubgroup, Subgroup.comap_equiv_eq_map_symm']
    exact hI hN hD he h₀ hc hcl Y n g hg

theorem iwahoriHeckeCorner : IwahoriHeckeCornerStatement.{i,x,y,r,u,w} :=
  iwahoriHeckeCorner_of_formulas iwahoriWeylLift iwahoriBruhat iwahoriIndex

end Langlands.Endoscopy.Weighted.Facet
