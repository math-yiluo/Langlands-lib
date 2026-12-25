import Langlands.Endoscopy.Tempered.PinnedCellStatement
import Langlands.Representation.Whittaker.BruhatHeredityProof

/-! # The ordinary equations on one cell from pinned rank-one comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal Induction
open scoped Classical

universe u v w i g r o a j t q f k l

section
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    {U : Subgroup G} {χ : U →* ℂˣ}

/-- Restriction to all summands detects a functional, including when
several summands are equivalent. -/
theorem Splitting.finiteFunctionals (s : Splitting.{g,r,r,t} π)
    (h : ∀ b, Outer.AtMostOne U χ (s.rep b)) : FiniteDimensional ℂ (functionals U χ π) := by
  have hf (b) : FiniteDimensional ℂ (functionals U χ (s.rep b)) := by
    rcases h b with hzero | hone
    · exact FiniteDimensional.of_injective (0 : functionals U χ (s.rep b) →ₗ[ℂ] ℂ)
        (fun _ _ _ => Subsingleton.elim _ _)
    · exact Module.finite_of_finrank_eq_succ hone
  let F : functionals U χ π →ₗ[ℂ] ∀ b, functionals U χ (s.rep b) :=
    LinearMap.pi fun b => functionalsComap (s.inc b)
  apply FiniteDimensional.of_injective F
  intro ℓ η he
  apply Subtype.ext
  ext v
  rw [← s.total v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ =>
    LinearMap.congr_fun (congrArg Subtype.val (congrFun he b)) (s.proj b v)

omit [TopologicalSpace G] in
/-- A functional for the full representation is one for its restriction
to a subgroup containing `U`, after transporting the character. -/
private theorem finiteOnRestriction {H : Subgroup G} (hU : U ≤ H)
    (hf : FiniteDimensional ℂ (functionals (U.subgroupOf H)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hU).toMonoidHom) (π.comp H.subtype))) :
    FiniteDimensional ℂ (functionals U χ π) := by
  let d := Subgroup.subgroupOfEquivOfLe hU
  let F : functionals U χ π →ₗ[ℂ] functionals (U.subgroupOf H)
      (χ.comp d.toMonoidHom) (π.comp H.subtype) :=
    { toFun := fun ℓ => ⟨ℓ.val, fun n v => ℓ.property (d n) v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective F
  intro ℓ η he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

/-- On a trivial group an admissible representation is finite dimensional,
hence so is its dual and every space of functionals in it. -/
private theorem finiteOnPoint [Subsingleton G] (ha : IsAdmissible π) :
    FiniteDimensional ℂ (functionals U χ π) := by
  let H : OpenSubgroup G := ⊤
  have hf := ha.2 H
  let f : V →ₗ[ℂ] fixedVectors π H.toSubgroup := LinearMap.id.codRestrict _ (by
    intro v g
    change π g.val v = v
    rw [Subsingleton.elim g.val 1, map_one]
    rfl)
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective f fun _ _ he =>
    congrArg Subtype.val he
  infer_instance

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G]
    [SecondCountableTopology G] {m : ℕ} {σ : SignedPermutation m}
    {D : Parabolic G} {w : Lift D D} {τ : Representation ℂ D.M V}
    {T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))} {L : Submodule ℂ (Module.Dual ℂ V)}

/-- Continue the normalized comparison for each functional, retaining
the chosen common cell on both sides of the equation. -/
theorem PinnedCell.equations (h : PinnedCell.{g,r,l} σ U χ D w τ T L) :
    CellEquations U χ D w τ T L := by
  obtain ⟨hs, hp, C, hd, ho, hk, h⟩ := h
  refine ⟨hs, hp, C, hd, ho, hk, fun ω hn => ?_⟩
  obtain ⟨p, hprime, F, E, x, d, roots, A, s, π, J, R, y, ha, hx, hnodup, he, hmem,
    hc, hr, hU, hχ, hC, hω, hτ, hT, hl, ht⟩ := h ω hn
  subst U τ
  obtain rfl := eq_of_heq hχ
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hT
  rw [← hω]
  exact ⟨y.Ω 0, y.Ωw 0, ⟨y.K, π, y.Ω, y.S, y.A, hl, y.source, rfl, HEq.rfl⟩, ht,
    hc.whittaker ha hx hnodup he y hmem hr⟩

end

/-- Under the hypotheses bundled in `Cells`, Bruhat heredity carries a
nonzero `(U, χ)`-functional on the normalized induction to a nonzero
`(N, ψ)`-functional on the Levi representation. -/
private theorem cellsNontrivial {G M : Type g} [Group G] [TopologicalSpace G] [Group M]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]
    {P : Subgroup G} {q : P →* M} {δ : SmoothCharacter ℂ P}
    {U : Subgroup G} {χ : U →* ℂˣ} {N : Subgroup M} {ψ : N →* ℂˣ}
    (cells : Cells P q δ U χ N ψ) {V : Type r} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) (hs : IsSmooth (π.comp q))
    (hn : Nontrivial (functionals U χ (normalizedSmoothInduced P δ (π.comp q)))) :
    Nontrivial (functionals N ψ π) := by
  obtain ⟨hp, hu, hc, hl, hχ, hg⟩ := cells
  obtain ⟨e⟩ := bruhatHeredity P U q δ χ N ψ π hp hu hc hl hχ hg hs
  exact e.toEquiv.nontrivial_congr.mpr hn

namespace TablePlace.SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} {S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}}

set_option maxHeartbeats 2000000 in
/-- Connected multiplicity one gives finite dimensional residual
Whittaker spaces; a trivial residual group needs only admissibility. -/
theorem ConnectedLines.finite (h : S.ConnectedLines) (b : P.residualOcc) :
    FiniteDimensional ℂ (functionals S.N₀ S.ξ (residualPart P b)) := by
  by_cases hG : Subsingleton (P.B.group P.p.residual).X
  · exact finiteOnPoint ((P.B.packet P.p.residual).label b).property
  rcases S.residual with ⟨-, ⟨hN, sel⟩, -⟩ | ⟨hB, hz, -⟩
  · obtain ⟨-, s, -⟩ := sel
    apply finiteOnRestriction hN
    apply (s b).finiteFunctionals
    intro n
    exact h hG hN b _ _ ((s b).adm n) ((s b).irr n) ((s b).inc n)
      (Function.LeftInverse.injective ((s b).retract n))
  · exact (hG (hB _ ((P.B.group_eq P.p.residual).trans hz))).elim

end TablePlace.SignedSource

set_option maxHeartbeats 3500000 in
/-- The full-group Jacquet equations from pinned comparisons on one cell
per inducing class, using only connected multiplicity one. -/
theorem pinnedCell : PinnedCellStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k,l} := by
  intro P _ _ S U χ e hl cells hs h
  refine ⟨cells, hs, hl.finite, fun c hn => ?_⟩
  have hL : Nontrivial (functionals (S.A.prod S.N₀) (character S.α S.ξ)
      (P.R.linear.inducing P.p c)) := by
    obtain ⟨_, b, rfl⟩ := c
    exact cellsNontrivial (G := (P.B.group P.x).X) (M := P.R.linear.Levi P.p)
      (P := P.parabolic) (q := (model P).project) (δ := (model P).half)
      (U := U) (χ := χ) (N := S.A.prod S.N₀) (ψ := character S.α S.ξ)
      cells (P.inducingAt b) (hs b) hn
  obtain ⟨Z, u, hu, hp⟩ := h c hL
  exact ⟨Z, u, hu, hp.equations⟩

end Langlands.Endoscopy.Tempered
