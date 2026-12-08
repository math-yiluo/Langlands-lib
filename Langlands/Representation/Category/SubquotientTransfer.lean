import Langlands.Representation.Classification.A6iiGeometric
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Filtration.NonzeroMapGradedPiece
import Langlands.Representation.Category.RestrictionSubquotients
import Langlands.Representation.Clifford.CoinductionIsotypic
import Langlands.Representation.Tensor.Finite
import Mathlib.RepresentationTheory.Semisimple

/-! # Moving irreducible subquotients along semisimple targets, finite powers and exact functors

* `WeylBranchPieces.exists_surjective_of_isSemisimple`: an irreducible subquotient of a semisimple
  representation is a quotient of it.
* `Langlands.Classification.A6ii.isSubquotient_of_injective`: the source of an injective intertwiner is a
  subquotient of its target.
* `WeylBranchPieces.IsSubquotient.apply_eq_smul`: an element acting as a scalar on a
  representation acts as the same scalar on its subquotients.
* `WeylBranchPieces.IsSubquotient.of_piRepresentation`: an irreducible subquotient of a finite
  power of a representation is a subquotient of the representation itself.
* `ObjectRepFiltration.exists_irreducible_subquotient_of_map_ne_zero`: a nonzero map from the
  image of a finite-length representation under an exact functor comes from an irreducible
  subquotient.
* `SmoothRep.restrictSubgroupFunctor_mapsShortExactIntertwiners`: restriction to a subgroup is
  exact.
* `FiniteTensor.exists_comp_externalMap_ne_zero`: if subrepresentations of every factor span it, a
  nonzero map out of an external tensor product is nonzero on the external tensor product of one
  subrepresentation of every factor.
-/

noncomputable section

open CategoryTheory

namespace Langlands.WeylBranchPieces

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- An actual subquotient of a semisimple representation is a quotient of it: project onto the
subrepresentation along a complement. -/
theorem exists_surjective_of_isSemisimple {A : Representation ℂ G V}
    {X : Representation ℂ G W} (hA : Representation.IsSemisimpleRepresentation A)
    (h : IsSubquotient A X) : ∃ f : A.IntertwiningMap X, Function.Surjective f := by
  obtain ⟨U, q, hq⟩ := h
  obtain ⟨U', hU'⟩ := exists_isCompl U
  have hd : U.toSubmodule ⊓ U'.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hU'.disjoint)
  have hs : U.toSubmodule ⊔ U'.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hU'.codisjoint)
  have hc : IsCompl U.toSubmodule U'.toSubmodule :=
    ⟨disjoint_iff.mpr hd, codisjoint_iff.mpr hs⟩
  let p := Submodule.projectionOnto U.toSubmodule U'.toSubmodule hc
  have hp (g : G) (v : V) : p (A g v) = U.toRepresentation g (p v) := by
    have hv : v ∈ U.toSubmodule ⊔ U'.toSubmodule := by
      rw [hs]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    have h1 : p y = ⟨y, hy⟩ := Submodule.projectionOnto_apply_left hc ⟨y, hy⟩
    have h2 : p z = 0 := Submodule.projectionOnto_apply_right hc ⟨z, hz⟩
    have h3 : p (A g y) = ⟨A g y, U.apply_mem_toSubmodule g hy⟩ :=
      Submodule.projectionOnto_apply_left hc ⟨A g y, U.apply_mem_toSubmodule g hy⟩
    have h4 : p (A g z) = 0 :=
      Submodule.projectionOnto_apply_right hc ⟨A g z, U'.apply_mem_toSubmodule g hz⟩
    rw [map_add, map_add, map_add, h1, h2, h3, h4, add_zero, add_zero]
    rfl
  let P : A.IntertwiningMap U.toRepresentation :=
    { toLinearMap := p
      isIntertwining' := fun g => LinearMap.ext fun v => hp g v }
  refine ⟨q.comp P, fun x => ?_⟩
  obtain ⟨u, rfl⟩ := hq x
  exact ⟨u, congrArg q (Submodule.projectionOnto_apply_left hc u)⟩

/-- A group element acting on a representation as a scalar acts as the same scalar on every
actual subquotient. -/
theorem IsSubquotient.apply_eq_smul {A : Representation ℂ G V} {Y : Representation ℂ G W}
    (h : IsSubquotient A Y) {g : G} {t : ℂ} (hg : ∀ v, A g v = t • v) (y : W) :
    Y g y = t • y := by
  obtain ⟨U, q, hq⟩ := h
  obtain ⟨x, rfl⟩ := hq y
  have hx : U.toRepresentation g x = t • x := Subtype.ext (hg x)
  rw [← Representation.IntertwiningMap.isIntertwining _ _ q g x, hx, map_smul]

/-- An irreducible actual subquotient of a finite power of a representation is an actual
subquotient of the representation. Take the last coordinate filtration step on which the quotient
map does not vanish; on it the quotient map factors through one coordinate. -/
theorem IsSubquotient.of_piRepresentation {E : Representation ℂ G V}
    {X : Representation ℂ G W} [X.IsIrreducible] {c : ℕ}
    (h : IsSubquotient (Clifford.piRepresentation fun _ : Fin c => E) X) :
    IsSubquotient E X := by
  classical
  obtain ⟨U, q, hq⟩ := h
  let P : ℕ → Prop := fun j => ∀ u : U.toSubmodule,
    (∀ l : Fin c, (l : ℕ) < j → (u : Fin c → V) l = 0) → q u = 0
  have hPc : P c := by
    intro u hu
    have hu0 : u = 0 := Subtype.ext (funext fun l => hu l l.isLt)
    rw [hu0, map_zero]
  have hP0 : ¬ P 0 := by
    intro h0
    have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) X.asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    obtain ⟨u, rfl⟩ := hq x
    exact hx (h0 u fun l hl => absurd hl (Nat.not_lt_zero _))
  have key : ∃ j, j < c ∧ ¬ P j ∧ P (j + 1) := by
    by_contra hne
    have hall : ∀ j, j ≤ c → ¬ P j := by
      intro j
      induction j with
      | zero => exact fun _ => hP0
      | succ k ih =>
        intro hk hPk
        exact hne ⟨k, by omega, ih (by omega), hPk⟩
    exact hall c le_rfl hPc
  obtain ⟨j, hjc, hj, hj1⟩ := key
  let l₀ : Fin c := ⟨j, hjc⟩
  -- the elements of `U` whose coordinates below `j` vanish
  let K : Submodule ℂ (Fin c → V) :=
    ⨅ l : Fin c, ⨅ (_ : (l : ℕ) < j), LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => V) l)
  have hK (v : Fin c → V) : v ∈ K ↔ ∀ l : Fin c, (l : ℕ) < j → v l = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  let U₁ : Subrepresentation (Clifford.piRepresentation fun _ : Fin c => E) :=
    { toSubmodule := U.toSubmodule ⊓ K
      apply_mem_toSubmodule := by
        intro g v hv
        refine ⟨U.apply_mem_toSubmodule g hv.1, (hK _).mpr fun l hl => ?_⟩
        change E g (v l) = 0
        rw [(hK v).mp hv.2 l hl, map_zero] }
  -- the coordinate `j`
  let g₀ : U₁.toRepresentation.IntertwiningMap E :=
    { toLinearMap := (LinearMap.proj (R := ℂ) (φ := fun _ => V) l₀) ∘ₗ U₁.toSubmodule.subtype
      isIntertwining' := fun g => LinearMap.ext fun v => rfl }
  let E' : Subrepresentation E :=
    { toSubmodule := LinearMap.range g₀.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, rfl⟩
        exact ⟨U₁.toRepresentation g v,
          (LinearMap.congr_fun (g₀.isIntertwining' g) v).trans rfl⟩ }
  let g₁ : U₁.toRepresentation.IntertwiningMap E'.toRepresentation :=
    { toLinearMap := g₀.toLinearMap.rangeRestrict
      isIntertwining' := fun g => LinearMap.ext fun v =>
        Subtype.ext (LinearMap.congr_fun (g₀.isIntertwining' g) v) }
  have hg₁ : Function.Surjective g₁ := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  let f₁ : U₁.toRepresentation.IntertwiningMap X :=
    { toLinearMap := q.toLinearMap ∘ₗ Submodule.inclusion (inf_le_left : U₁.toSubmodule ≤ _)
      isIntertwining' := fun g => LinearMap.ext fun v =>
        LinearMap.congr_fun (q.isIntertwining' g) ⟨v.1, v.2.1⟩ }
  have hker : g₁.toLinearMap.ker ≤ f₁.toLinearMap.ker := by
    intro v hv
    have hv0 : (v : Fin c → V) l₀ = 0 := congrArg Subtype.val hv
    refine hj1 ⟨v.1, v.2.1⟩ fun l hl => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
    · exact (hK _).mp v.2.2 l hl
    · have hl' : l = l₀ := Fin.ext hl
      rw [hl']
      exact hv0
  obtain ⟨f, hf⟩ := exists_descend g₁ f₁ hg₁ hker
  have hf0 : f ≠ 0 := by
    intro h0
    apply hj
    intro u hu
    have hu1 : (u : Fin c → V) ∈ U₁.toSubmodule := ⟨u.2, (hK _).mpr hu⟩
    have h1 := hf ⟨u, hu1⟩
    rw [h0] at h1
    exact h1.symm
  exact ⟨E', f, (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf0⟩

end Langlands.WeylBranchPieces

namespace Langlands.ObjectRepFiltration

universe uG uH uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

/-- A nonzero map from the image of a finite-length representation `A` under an exact functor
`J` comes from an irreducible actual subquotient `E` of `A`: some map from `J E` is nonzero. Take a
composition series of `A`, its image filtration, and the first step on which the map does not
vanish. -/
theorem exists_irreducible_subquotient_of_map_ne_zero
    {A : SmoothRep.{0, uG, uV} ℂ G} (hA : A.HasFiniteLength)
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    [J.PreservesZeroMorphisms]
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    {Y : Type uW} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y}
    (f : (J.obj A).representation.IntertwiningMap τ) (hf : f ≠ 0) :
    ∃ E : SmoothRep.{0, uG, uV} ℂ G, E.IsIrreducible ∧ SmoothRep.IsSubquotient E A ∧
      ∃ g : (J.obj E).representation.IntertwiningMap τ, g ≠ 0 := by
  obtain ⟨c, hzero, htop⟩ := isFiniteLength_iff_exists_compositionSeries.mp hA
  obtain ⟨s, hs⟩ :=
    LengthCriterionProof.hasCompositionSeriesLength_of_compositionSeries c hzero htop
  let t := s.exactSmoothImage J
  obtain ⟨i, hi, hne⟩ := t.exists_mapFromGraded_ne_zero f hf
  let e := s.exactSmoothImageGradedIso J hJ i
  refine ⟨s.smoothGradedObject i, hs i, s.smoothGradedObject_isSubquotient i,
    (t.mapFromGraded f i hi).comp (SmoothRep.hom e.inv), fun h0 => hne ?_⟩
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have hx : SmoothRep.hom e.inv (SmoothRep.hom e.hom x) = x :=
    congrArg (fun φ => SmoothRep.hom φ x) e.hom_inv_id
  have h1 : ((t.mapFromGraded f i hi).comp (SmoothRep.hom e.inv)) (SmoothRep.hom e.hom x) = 0 := by
    rw [h0]
    rfl
  change t.mapFromGraded f i hi x = 0
  rw [← hx]
  exact h1

end Langlands.ObjectRepFiltration

namespace Langlands.SmoothRep

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- Restriction to a subgroup keeps the underlying linear maps, so it is exact. -/
theorem restrictSubgroupFunctor_mapsShortExactIntertwiners (N : Subgroup G) :
    Derivative.Mirabolic.MapsShortExactIntertwiners (restrictSubgroupFunctor.{uG, uV} N) :=
  fun _ _ _ _ _ hi hq hex => ⟨hi, hex, hq⟩

end Langlands.SmoothRep

namespace Langlands.FiniteTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*} [∀ i, Group (H i)]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- If, in every factor, finitely many subrepresentations span the factor, a nonzero intertwiner
out of the external tensor product is nonzero on the external tensor product of one chosen
subrepresentation of every factor: expand a pure tensor multilinearly. -/
theorem exists_comp_externalMap_ne_zero (ρ : ∀ i, Representation ℂ (H i) (V i))
    {m : ι → ℕ} (U : ∀ i, Fin (m i) → Subrepresentation (ρ i))
    (hU : ∀ i, (⨆ j, (U i j).toSubmodule) = ⊤)
    {τ : Representation ℂ (∀ i, H i) Y} (w : (external ρ).IntertwiningMap τ) (hw : w ≠ 0) :
    ∃ j : ∀ i, Fin (m i),
      w.comp (externalMap fun i => WeylBranchPieces.subtypeMap (U i (j i))) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hw
  have hmem (i : ι) (x : V i) :
      x ∈ ⨆ j ∈ (Finset.univ : Finset (Fin (m i))), (U i j).toSubmodule := by
    have hx : x ∈ ⨆ j, (U i j).toSubmodule := by
      rw [hU i]
      exact Submodule.mem_top
    exact (iSup_le fun j => le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.univ) =>
      (U i j).toSubmodule) j (Finset.mem_univ j) le_rfl) hx
  refine Representation.IntertwiningMap.ext (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
  choose μ hμ using fun i => (Submodule.mem_iSup_finset_iff_exists_sum _ (x i)).mp (hmem i (x i))
  have hx : x = fun i => ∑ j, ((μ i j : (U i j).toSubmodule) : V i) := funext fun i => (hμ i).symm
  change w (PiTensorProduct.tprod ℂ x) = (0 : (external ρ).IntertwiningMap τ)
    (PiTensorProduct.tprod ℂ x)
  rw [hx, MultilinearMap.map_sum, map_sum]
  refine (Finset.sum_eq_zero fun j _ => ?_).trans rfl
  have h1 := congrArg (fun T => T (PiTensorProduct.tprod ℂ fun i => μ i (j i))) (hcon j)
  simp only [Representation.IntertwiningMap.comp_apply, externalMap_tprod] at h1
  exact h1

end Langlands.FiniteTensor
