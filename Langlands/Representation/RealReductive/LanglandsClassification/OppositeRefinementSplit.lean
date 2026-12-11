import Langlands.Representation.RealReductive.LanglandsClassification.OppositeCoefficientXi
import Langlands.Representation.Archimedean.CoverRefinementSubgroups
import Langlands.Representation.RealReductive.MinimalRefinementParameter

/-! # Split coordinates under minimal refinement -/

set_option autoImplicit false

noncomputable section

universe u v

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}

variable (h : P.IsMinimalRefinement S)

local notation "T" => zeroLeviRefinement h

private theorem coe_mem_refinement_nilradical {n : P.zeroLeviSubgroup}
    (hn : n ∈ (T).nilradicalSubgroup) : (n : G) ∈ S.nilradicalSubgroup := by
  refine (show (T).nilradicalSubgroup ≤ S.nilradicalSubgroup.comap P.zeroLeviSubgroup.subtype
    from (Subgroup.closure_le _).mpr ?_) hn
  rintro _ ⟨Y, hY, rfl⟩
  change (P.zeroLevi.exp Y : G) ∈ S.nilradicalSubgroup
  have he : (P.zeroLevi.exp Y : G) = R.exp (P.zeroLeviLieInclusion Y) := by
    apply R.toUnits_injective
    rw [← P.zeroLevi_toUnits_apply, P.zeroLevi.toUnits_exp, R.toUnits_exp]
    rfl
  rw [he]
  exact S.exp_mem_nilradicalSubgroup (nilradical_zeroLeviRefinement_le h hY)

private theorem coe_mem_refinement_levi {z : P.zeroLeviSubgroup}
    (hz : z ∈ (T).leviSubgroup) : (z : G) ∈ S.leviSubgroup := by
  intro H hH
  rw [← splitPart_sup_zeroLeviRefinement h] at hH
  obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hH
  rw [map_add, z.property.1 _ hX]
  exact congrArg (X + ·) (hz Y hY)

private theorem coe_refinement_splitPartExp (X : (T).splitPart) :
    (((T).splitPartExp X : P.zeroLeviSubgroup) : G) =
      (S.splitPartExp ⟨X, X.property.1⟩ : G) := by
  apply R.toUnits_injective
  rw [(T).coe_splitPartExp, S.coe_splitPartExp, ← P.zeroLevi_toUnits_apply,
    P.zeroLevi.toUnits_exp, R.toUnits_exp]

private theorem refinement_splitCoord (z : (T).leviSubgroup) :
    S.splitCoord ⟨((z : P.zeroLeviSubgroup) : G), coe_mem_refinement_levi h z.property⟩ =
      ⟨(T).splitCoord z, ((T).splitCoord z).property.1⟩ := by
  let X : S.splitPart := ⟨(T).splitCoord z, ((T).splitCoord z).property.1⟩
  let m := (T).zeroLeviPart z
  have hm : ((m : P.zeroLeviSubgroup) : G) ∈ S.zeroLeviSubgroup := by
    rw [← map_zeroLeviRefinement_zeroLeviSubgroup h]
    exact ⟨(m : P.zeroLeviSubgroup), m.property, rfl⟩
  have he : (⟨((z : P.zeroLeviSubgroup) : G), coe_mem_refinement_levi h z.property⟩ :
      S.leviSubgroup) = (⟨((m : P.zeroLeviSubgroup) : G), hm.1⟩ : S.leviSubgroup) *
        S.splitPartExp X := by
    apply Subtype.ext
    change ((z : P.zeroLeviSubgroup) : G) = (m : P.zeroLeviSubgroup) * (S.splitPartExp X : G)
    rw [← coe_refinement_splitPartExp h ((T).splitCoord z)]
    exact congrArg Subtype.val ((T).zeroLeviPart_mul_splitPartExp z).symm
  rw [he, S.splitCoord_mul_splitPartExp hm]

variable (P)

private theorem exists_inducingLevi_mul_nilradical (s : P.inducingSubgroup) :
    ∃ n : P.nilradicalSubgroup, (P.inducingLevi s : G) * n = s := by
  obtain ⟨z, hz, n, hn, he⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.property
  exact ⟨⟨n, hn⟩, (P.inducingLevi_eq hz hn he).symm ▸ he⟩

private theorem inductionSplitCoord_compact_mul_levi_mul_nilradical
    (k : R.maximalCompact) (z : P.leviSubgroup) (n : P.nilradicalSubgroup) :
    P.inductionSplitCoord ((k : G) * ((z : G) * n)) = P.splitCoord z := by
  let s : P.inducingSubgroup := ⟨(z : G) * n, P.inducingSubgroup.mul_mem
    (P.leviSubgroup_le_inducingSubgroup z.property)
    (P.nilradicalSubgroup_le_inducingSubgroup n.property)⟩
  have hz : P.inducingLevi s = z := Subtype.ext (P.inducingLevi_eq z.property n.property rfl)
  exact (P.inductionSplitCoord_compact_mul_inducing k s).trans (congrArg P.splitCoord hz)

theorem inductionSplitCoord_mul_left_compact (k : R.maximalCompact) (g : G) :
    P.inductionSplitCoord ((k : G) * g) = P.inductionSplitCoord g := by
  obtain ⟨c, s, hs⟩ := P.exists_compact_mul_inducing g
  rw [← hs, ← mul_assoc]
  exact (P.inductionSplitCoord_compact_mul_inducing (k * c) s).trans
    (P.inductionSplitCoord_compact_mul_inducing c s).symm

variable {P}

/-- The split part of an inducing element adds to the refined split coordinate.
The zero-Levi part remains as a right multiplier. -/
theorem inductionSplitCoord_refinement_mul_inducing (g : G) (s : P.inducingSubgroup) :
    S.inductionSplitCoord (g * (s : G)) =
      S.inductionSplitCoord (g * (P.zeroLeviPart (P.inducingLevi s) : G)) +
        Submodule.inclusion h.2.1 (P.splitCoord (P.inducingLevi s)) := by
  let z := P.inducingLevi s
  let X := P.splitCoord z
  let Y : S.splitPart := Submodule.inclusion h.2.1 X
  let a := S.splitPartExp Y
  let m := P.zeroLeviPart z
  obtain ⟨n, hn⟩ := P.exists_inducingLevi_mul_nilradical s
  have hN : P.nilradicalSubgroup ≤ S.nilradicalSubgroup := by
    rw [← P.coverN_id, ← S.coverN_id]
    exact coverN_le_of_minimalRefinement (MonoidHom.id G) h
  let b : S.inducingSubgroup := ⟨(a : G) * (n : G), S.inducingSubgroup.mul_mem
    (S.leviSubgroup_le_inducingSubgroup a.property)
    (S.nilradicalSubgroup_le_inducingSubgroup (hN n.property))⟩
  have hb : S.inducingLevi b = a :=
    Subtype.ext (S.inducingLevi_eq a.property (hN n.property) rfl)
  have hs : (g * (m : G)) * (b : G) = g * (s : G) := by
    change (g * (m : G)) * ((P.splitPartExp X : G) * (n : G)) = _
    rw [mul_assoc, ← mul_assoc (m : G), P.zeroLeviPart_mul_splitPartExp, hn]
  rw [← hs, S.inductionSplitCoord_mul_inducing, hb, S.splitCoord_splitPartExp]

/-- The two summands of the split coordinate are the original coordinate and
 the coordinate in the zero Levi after right translation by its compact subgroup. -/
theorem inductionSplitCoord_refinement (g : G) (k : P.zeroLevi.maximalCompact) :
    S.inductionSplitCoord (g * ((k : P.zeroLeviSubgroup) : G)) =
      ⟨P.inductionSplitCoord g, h.2.1 (P.inductionSplitCoord g).property⟩ +
      ⟨(T).inductionSplitCoord (P.inductionZeroLeviPart g * k),
        ((T).inductionSplitCoord (P.inductionZeroLeviPart g * k)).property.1⟩ := by
  let k₀ : P.zeroLeviSubgroup := k
  let z := P.inducingLevi (P.inducingPart g)
  let m := P.inductionZeroLeviPart g
  let X := P.inductionSplitCoord g
  let a := P.splitPartExp X
  obtain ⟨n, hn⟩ := P.exists_inducingLevi_mul_nilradical (P.inducingPart g)
  have hg : (P.compactPart g : G) * (((m : G) * (a : G)) * (n : G)) = g := by
    rw [show (m : G) * (a : G) = z from P.zeroLeviPart_mul_splitPartExp z, hn]
    exact P.compactPart_mul_inducingPart g
  obtain ⟨d, s, hs⟩ := (T).exists_compact_mul_inducing (m * k₀)
  let w := (T).inducingLevi s
  obtain ⟨r, hr⟩ := (T).exists_inducingLevi_mul_nilradical s
  have hw : (d : P.zeroLeviSubgroup) * ((w : P.zeroLeviSubgroup) * (r : P.zeroLeviSubgroup)) =
      m * k₀ := by rw [hr, hs]
  let dG : R.maximalCompact := ⟨((d : P.zeroLeviSubgroup) : G), by
    have hK : P.zeroLevi.maximalCompact ≤ R.maximalCompact.subgroupOf P.zeroLeviSubgroup :=
      P.zeroLevi_maximalCompact.le
    exact hK d.property⟩
  let kL : P.leviSubgroup := ⟨(k₀ : G), k₀.property.1⟩
  let n' := P.nilradicalLeviConj kL⁻¹ n
  let b : S.leviSubgroup := ⟨(w : P.zeroLeviSubgroup), coe_mem_refinement_levi h w.property⟩
  let aS := S.splitPartExp ⟨X, h.2.1 X.property⟩
  let rG : P.zeroLeviSubgroup := r
  have hN : P.nilradicalSubgroup ≤ S.nilradicalSubgroup := by
    rw [← P.coverN_id, ← S.coverN_id]
    exact coverN_le_of_minimalRefinement (MonoidHom.id G) h
  let ns : S.nilradicalSubgroup := ⟨(rG : G) * (n' : G), S.nilradicalSubgroup.mul_mem
    (coe_mem_refinement_nilradical h r.property) (hN n'.property)⟩
  have ha : (aS : G) = (a : G) := rfl
  have hcomm (y : P.zeroLeviSubgroup) : Commute (y : G) (a : G) :=
    (P.commute_splitPartExp (⟨(y : G), y.property.1⟩ : P.leviSubgroup) X).map
      P.leviSubgroup.subtype
  have hdec : g * (k₀ : G) = ((P.compactPart g * dG : R.maximalCompact) : G) *
      (((b * aS : S.leviSubgroup) : G) * (ns : G)) := by
    have hkg : (k₀ : G) * (n' : G) = (n : G) * (k₀ : G) := by
      change (k₀ : G) * ((k₀ : G)⁻¹ * (n : G) * ((k₀ : G)⁻¹)⁻¹) = _
      group
    have hmg := congrArg (fun y : P.zeroLeviSubgroup => (y : G)) hw
    change (dG : G) * ((b : G) * (rG : G)) = (m : G) * (k₀ : G) at hmg
    calc
      _ = (P.compactPart g : G) * ((m : G) * ((a : G) * ((n : G) * (k₀ : G)))) := by
        simpa only [mul_assoc] using congrArg (· * (k₀ : G)) hg.symm
      _ = (P.compactPart g : G) * (((m : G) * (k₀ : G)) * ((a : G) * (n' : G))) := by
        rw [← hkg, ← mul_assoc (a : G), ← (hcomm k₀).eq]
        simp only [mul_assoc]
      _ = _ := by
        rw [← hmg]
        change (P.compactPart g : G) * ((dG : G) * ((b : G) * (rG : G)) *
          ((a : G) * (n' : G))) = ((P.compactPart g : G) * (dG : G)) *
            (((b : G) * (aS : G)) * ((rG : G) * (n' : G)))
        rw [ha]
        simp only [← mul_assoc]
        rw [mul_assoc (_ * (b : G)) (rG : G) (a : G), (hcomm rG).eq, ← mul_assoc]
  have hT : (T).inductionSplitCoord (m * k₀) = (T).splitCoord w := by
    rw [← hs, (T).inductionSplitCoord_compact_mul_inducing]
  change S.inductionSplitCoord (g * (k₀ : G)) =
    ⟨X, h.2.1 X.property⟩ + ⟨(T).inductionSplitCoord (m * k₀), _⟩
  rw [hdec, S.inductionSplitCoord_compact_mul_levi_mul_nilradical,
    S.splitCoord_mul, S.splitCoord_splitPartExp, refinement_splitCoord h w, hT, add_comm]

end Langlands.RealReductive.ParabolicPair
