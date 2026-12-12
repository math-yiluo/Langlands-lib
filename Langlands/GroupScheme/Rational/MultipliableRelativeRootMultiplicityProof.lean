import Langlands.GroupScheme.Rational.MultipliableRelativeRootMultiplicityStatement
import Langlands.GroupScheme.Rational.SimpleRootFiberUnitary
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Lie.RootOrbitRelativeWeights
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.WeightSpaceScalarExtension
import Langlands.LinearAlgebra.SubmoduleFinrank

/-! # Counting the absolute roots over a multipliable relative root -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.GroupScheme

private theorem finrank_restrictedWeight_eq_ncard
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (f : S ⟶ T) (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j) (hfin : (roots j).Finite)
    (a : characterLattice S) (ha : a ≠ 0) :
    Module.finrank k (weightSpace (CommGroupScheme.groupHom f ≫ j) a) =
      {χ ∈ roots j | f ≫ χ = a}.ncard := by
  classical
  let I := {β : roots j // f ≫ β.val = a}
  let g : I → characterLattice T := fun β => β.val.val
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
  have he : Set.range g = {χ ∈ roots j | f ≫ χ = a} := by
    ext χ
    exact ⟨by rintro ⟨β, rfl⟩; exact ⟨β.val.property, β.property⟩,
      fun h => ⟨⟨⟨χ, h.1⟩, h.2⟩, rfl⟩⟩
  let : Finite (roots j) := hfin
  let : Fintype I := Fintype.ofFinite I
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  have hdim (β : I) : Module.finrank k (weightSpace j (g β)) = 1 := by
    obtain ⟨e⟩ := splitRootLieLine k G hG T hT j hj (g β) β.val.property
    rw [← e.finrank_eq, Module.finrank_self]
  have hind := isInternal_weightSpace_of_isSplitTorus k G T hT j
  have h := Langlands.Plancherel.finrank_biSup_eq_sum
    (hind.submodule_iSupIndep.comp hg) (Finset.univ : Finset I)
  rw [weightSpace_comp_eq_iSup_roots hT hS f j a ha, ← he, Set.ncard_range_of_injective hg,
    Nat.card_eq_fintype_card]
  have heq : (⨆ β ∈ (Finset.univ : Finset I), weightSpace j (g β)) =
      ⨆ β, weightSpace j (g β) := by
    apply le_antisymm
    · exact iSup_le fun β => iSup_le fun _ => le_iSup (fun b => weightSpace j (g b)) β
    · exact iSup_le fun β => le_iSup_of_le β
        (le_iSup (fun _ : β ∈ (Finset.univ : Finset I) => weightSpace j (g β)) (Finset.mem_univ β))
  change Module.finrank k ↥(⨆ β ∈ (Finset.univ : Finset I), weightSpace j (g β)) = _ at h
  rw [heq] at h
  simpa [Function.comp_def, hdim] using h

private theorem pairedFiberCount {X Y : Type*} [AddCommGroup Y]
    (R : Set X) (hR : R.Finite) (f : X → Y) (a : Y) (ha : a ≠ 0)
    (hlim : ∀ x ∈ R, ∀ m : ℕ, f x = m • a → m = 1 ∨ m = 2)
    {n : ℕ} (u : Fin (n * 3) → X) (v : Fin n → X)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hu' : ∀ x, x ∈ Set.range u ↔ x ∈ R ∧ ∃ m : ℕ, 0 < m ∧ f x = m • a)
    (hv' : ∀ x, x ∈ Set.range v ↔ x ∈ R ∧ ∃ m : ℕ, 0 < m ∧ f x = m • (2 • a)) :
    {x ∈ R | f x = a}.ncard = 2 * {x ∈ R | f x = 2 • a}.ncard := by
  let A := {x ∈ R | f x = a}
  let B := {x ∈ R | f x = 2 • a}
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x hx hy => ha ?_
    have he : a + a = a + 0 := by rw [← two_nsmul, ← hy.2, hx.2, add_zero]
    exact add_left_cancel he
  have hU : Set.range u = A ∪ B := by
    ext x
    rw [hu']
    constructor
    · rintro ⟨hx, m, _, hm⟩
      rcases hlim x hx m hm with rfl | rfl
      · exact Or.inl ⟨hx, by simpa using hm⟩
      · exact Or.inr ⟨hx, hm⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, 1, one_pos, by rw [one_nsmul]; exact hx.2⟩
      · exact ⟨hx.1, 2, two_pos, hx.2⟩
  have hV : Set.range v = B := by
    ext x
    rw [hv']
    constructor
    · rintro ⟨hx, m, _, hm⟩
      rw [smul_smul] at hm
      have hm' := hlim x hx (m * 2) hm
      have hm2 : m * 2 = 2 := by omega
      rw [hm2] at hm
      exact ⟨hx, hm⟩
    · exact fun hx => ⟨hx.1, 1, one_pos, by rw [one_nsmul]; exact hx.2⟩
  have h₁ := Set.ncard_range_of_injective hu
  have h₂ := Set.ncard_range_of_injective hv
  rw [hU, Set.ncard_union_eq hd (hR.sep _) (hR.sep _), Nat.card_fin] at h₁
  rw [hV, Nat.card_fin] at h₂
  change A.ncard = 2 * B.ncard
  omega

open SimpleRootFiber in
/-- The two simple absolute roots in each pair contribute to the first
weight space and their sum contributes to the second. -/
theorem multipliableRelativeRootMultiplicity : MultipliableRelativeRootMultiplicityStatement.{u} := by
  classical
  intro k _ G hG S T i hi j hj hcent
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  intro a ha h2a
  have hjc := hj.2.1
  have hc : (torusCentralizer i).IsRepresentedBy j := ⟨hjc.mono_overHom, hcent.symm⟩
  obtain ⟨s, _, hs⟩ := hi.1.factorInClosedSubgroup hjc ((range_le_torusCentralizer i).trans hcent.le)
  subst i
  let : IsAffineHom T.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType T.toGrp.X.hom := hjc.locallyOfFiniteType
  let f : S ⟶ T := Additive.ofMul s
  let : Mono (s ≫ j).hom.hom.left := hi.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom f ≫ j).hom.hom.left := hi.isSplitSubtorus.mono
  have hR : HasRelativeRootSystem (s ≫ j) := relativeRootSystem k G hG S (s ≫ j) hi
  have hind : a ∈ RelativeRoot.indivisibleRoots (s ≫ j) := by
    refine ⟨ha, ?_⟩
    intro b hb m hm he
    apply hR.nsmul_not_mem_of_three_le hb (n := 2 * m) (by omega)
    rw [← smul_smul, he]
    exact h2a
  obtain ⟨ν, hν, hsimple⟩ :=
    RelativeRoot.exists_isGenericCocharacter_mem_simpleRelativeRoots (s ≫ j) hR hi.1.1 hind
  have hself : torusCentralizer j = SubgroupFunctor.range j :=
    le_antisymm ((torusCentralizer_le_of_factor j (s ≫ j) s rfl).trans hcent.le)
      (range_le_torusCentralizer j)
  obtain ⟨K, _, _, _, _, hK⟩ := torusFiniteGaloisSplitting k T.toGrp hj.1
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  let bK := algebraBaseMap k K
  let G' := (GroupScheme.baseChange bK).obj G
  let T' := (CommGroupScheme.baseChange bK).obj T
  let j' : T'.toGrp ⟶ G' := (GroupScheme.baseChange bK).map j
  let f' := (CommGroupScheme.baseChange bK).map f
  let c := characterLattice.baseChange bK S
  have hGK : IsConnectedReductive G' := hG.baseChange_of_algebraicExtension (K := K)
  let : IsAffineHom G'.X.hom := hGK.isAffineHom
  let : Smooth G'.X.hom := hGK.smooth
  let : LocallyOfFiniteType G'.X.hom := inferInstance
  have hjK : IsMaximalTorus (T := T') j' :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K hj.1 hjc hself
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K G' hGK T' hK j' hjK
  let : Finite J := hJ
  let : P.IsReduced := hred
  have hfin : (roots j').Finite := by
    rw [← hP.2.1]
    exact Set.finite_range _
  have hS : IsSplitTorus S.toGrp := hi.1.1
  have hn (x : characterLattice S) (hx : x ≠ 0) : c x ≠ 0 :=
    (characterLattice.baseChangeEquiv bK S hS).map_ne_zero_iff.mpr hx
  have hdim (x : characterLattice S) (hx : x ≠ 0) :
      Module.finrank k (weightSpace (s ≫ j) x) = {χ ∈ roots j' | f' ≫ χ = c x}.ncard := by
    rw [← finrank_weightSpace_baseChange (K := K) hS (s ≫ j) x, CategoryTheory.Functor.map_comp]
    exact finrank_restrictedWeight_eq_ncard hGK (hS.baseChange bK) hK f' j' hjK hfin (c x) (hn x hx)
  rw [hdim a ha.1, hdim (2 • a) h2a.1, map_nsmul]
  let D := fiberPartnerData k K f j hP hi hc hK ν hν hGK hjK hjc hsimple h2a
  let e := fiberOrientationEquiv k K f j hP hi hc hK ν hν hGK hjK hjc hsimple h2a
  refine pairedFiberCount (roots j') hfin (fun χ => f' ≫ χ) (c a) (hn a ha.1) ?_
    (D.upperPieceEnum e) (D.doubleRoot e)
    (upperPieceEnum_injective k K f j hP hi hc hK ν hν hGK hjK hjc hsimple h2a)
    (D.doubleRoot_injective e)
    (mem_range_upperPieceEnum_iff k K f j hP hi hc hK ν hν hGK hjK hjc hsimple h2a hR) ?_
  · intro χ hχ m hm
    obtain ⟨idx, rfl⟩ : χ ∈ Set.range P.root := hP.2.1.symm ▸ hχ
    exact eq_one_or_two_of_restrict k K f j hP hi hc hK ν hsimple hR idx hm
  · intro χ
    rw [← map_nsmul]
    exact mem_range_doubleRoot_iff k K f j hP hi hc hK ν hν hGK hjK hjc hsimple h2a hR χ

end Langlands.GroupScheme
