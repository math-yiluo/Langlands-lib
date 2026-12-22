import Langlands.Representation.Aubert.General.OppositeCellIntertwining
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Induction.OpenAdjunction

/-! # The open-cell unit of opposite induction followed by Jacquet restriction -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.Aubert.General

universe u w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M N U : Subgroup G}
  (h : IsSemidirectDecomposition P M N) (hN : IsClosed (N : Set G))
  (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G))

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

section Cells

variable {h hN}

/-- A morphism of inducing representations commutes with the normalized inducing actions. -/
theorem hom_inducingRepresentation {A B : SmoothRep.{0, u, w} ℂ M} (f : A ⟶ B) (p : P)
    (t : A) :
    SmoothRep.hom f (inducingRepresentation h hN A p t) =
      inducingRepresentation h hN B p (SmoothRep.hom f t) := by
  change SmoothRep.hom f ((HaarModulus.closedHalfCharacter N hN P h.le_normalizer p : ℂ) •
      A.representation (h.projection p) t) =
    (HaarModulus.closedHalfCharacter N hN P h.le_normalizer p : ℂ) •
      B.representation (h.projection p) (SmoothRep.hom f t)
  rw [map_smul, (SmoothRep.hom f).isIntertwining]

/-- A morphism of inducing representations preserves the vectors fixed by `P ∩ K`. -/
theorem hom_mem_fixed_conjOpenSubgroup {A B : SmoothRep.{0, u, w} ℂ M} (f : A ⟶ B)
    (K : OpenSubgroup G) {t : A}
    (ht : t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup) :
    SmoothRep.hom f t ∈ fixedVectors (inducingRepresentation h hN B)
      (Induction.conjOpenSubgroup P K 1).toSubgroup := by
  intro p
  change inducingRepresentation h hN B p.val (SmoothRep.hom f t) = SmoothRep.hom f t
  rw [← hom_inducingRepresentation f]
  exact congrArg (SmoothRep.hom f) (ht p)

/-- Induction of a morphism carries the open-cell function of `t` to that of its image. -/
theorem map_cellFunction {A B : SmoothRep.{0, u, w} ℂ M} (f : A ⟶ B)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (t : A)
    (ht : t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup)
    (hft : SmoothRep.hom f t ∈ fixedVectors (inducingRepresentation h hN B)
      (Induction.conjOpenSubgroup P K 1).toSubgroup) :
    SmoothRep.hom ((normalizedInductionFunctor h hN).map f) (cellFunction h hN A K hK t ht) =
      cellFunction h hN B K hK (SmoothRep.hom f t) hft := by
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro y
  change Induction.eval P (inducingRepresentation h hN B)
      (SmoothRep.hom ((normalizedInductionFunctor h hN).map f) (cellFunction h hN A K hK t ht)) y =
    Induction.eval P (inducingRepresentation h hN B) (cellFunction h hN B K hK (SmoothRep.hom f t) hft) y
  refine (normalizedInductionFunctor_map_eval h hN f _ y).trans ?_
  by_cases hy : ∃ p : P, ∃ k : K, y = (p : G) * (k : G)
  · obtain ⟨p, k, rfl⟩ := hy
    rw [cellFunction_apply, cellFunction_apply, hom_inducingRepresentation]
  · rw [cellFunction_eq_zero A K hK t ht y hy, cellFunction_eq_zero B K hK _ hft y hy, map_zero]

/-- If an induced function is invariant at `x` under left multiplication by `L`, its
value at `x` is fixed by `P ∩ L`. -/
theorem eval_mem_fixed_of_forall_mul (A : SmoothRep.{0, u, w} ℂ M) (L : OpenSubgroup G)
    (f : (normalizedInductionFunctor h hN).obj A) (x : G)
    (hinv : ∀ l ∈ L, Induction.eval P (inducingRepresentation h hN A) f (l * x) =
      Induction.eval P (inducingRepresentation h hN A) f x) :
    Induction.eval P (inducingRepresentation h hN A) f x ∈
      fixedVectors (inducingRepresentation h hN A)
        (Induction.conjOpenSubgroup P L 1).toSubgroup := by
  intro p
  have hp : ((p.val : P) : G) ∈ L := by
    have := (Induction.mem_conjOpenSubgroup (P := P) (K := L) (i := 1) (p := p.val)).mp p.2
    simpa using this
  change inducingRepresentation h hN A p.val
      (Induction.eval P (inducingRepresentation h hN A) f x) = _
  exact (Induction.eval_covariant P (inducingRepresentation h hN A) f p.val x).symm.trans
    (hinv _ hp)

/-- **Open-cell decomposition.** Let `L` be a compact open subgroup with `L ⊆ P (L ∩ U)`,
and `T ⊆ U` a finite set of representatives of distinct cosets `L x`. An induced function
supported in `P L T` and left `L`-invariant at the points of `T` is the sum of the
`x⁻¹`-translates of the open-cell functions of level `L` with values `f(x)`. -/
theorem eq_sum_translate_cellFunction (A : SmoothRep.{0, u, w} ℂ M)
    (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    (L : OpenSubgroup G) (hL : IsCompact (L : Set G)) (hfac : IsOppositeCellLevel P U L)
    (T : Finset G) (hTU : ∀ x ∈ T, x ∈ U) (hT : ∀ x ∈ T, ∀ y ∈ T, y * x⁻¹ ∈ L → x = y)
    (f : (normalizedInductionFunctor h hN).obj A)
    (hsupp : ∀ y : G, Induction.eval P (inducingRepresentation h hN A) f y ≠ 0 →
      ∃ p ∈ P, ∃ x ∈ T, ∃ l ∈ L, y = p * (l * x))
    (hinv : ∀ x ∈ T, ∀ l ∈ L, Induction.eval P (inducingRepresentation h hN A) f (l * x) =
      Induction.eval P (inducingRepresentation h hN A) f x) :
    f = ∑ x : T, ((normalizedInductionFunctor h hN).obj A).representation (x : G)⁻¹
      (cellFunction h hN A L hL (Induction.eval P (inducingRepresentation h hN A) f x)
        (eval_mem_fixed_of_forall_mul A L f x (hinv x x.2))) := by
  classical
  let σ := inducingRepresentation h hN A
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro y
  refine Eq.trans ?_ (Induction.FiniteProductTensorBijective.eval_sum P σ Finset.univ _ y).symm
  change Induction.eval P σ f y = ∑ x : T, Induction.eval P σ
    (cellFunction h hN A L hL (Induction.eval P σ f x)
      (eval_mem_fixed_of_forall_mul A L f x (hinv x x.2))) (y * (x : G)⁻¹)
  by_cases hy : ∃ x ∈ T, ∃ p : P, ∃ l : L, y = (p : G) * ((l : G) * x)
  · obtain ⟨x₀, hx₀, p, l, rfl⟩ := hy
    rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
    · have he : (p : G) * ((l : G) * x₀) * x₀⁻¹ = (p : G) * (l : G) := by group
      rw [he, cellFunction_apply]
      exact (Induction.eval_covariant P σ f p (l * x₀)).trans (congrArg _ (hinv x₀ hx₀ l l.2))
    · intro x _ hne
      apply cellFunction_eq_zero
      rintro ⟨p₂, k, hk⟩
      apply hne
      obtain ⟨p₁, hp₁, u₁, hu₁, hu₁L, hl⟩ := hfac l l.2
      obtain ⟨p₃, hp₃, u₃, hu₃, hu₃L, hkf⟩ := hfac k k.2
      have hxU := hTU x x.2
      have hx₀U := hTU x₀ hx₀
      have heq : u₁ * x₀ * (x : G)⁻¹ * u₃⁻¹ = ((p : G) * p₁)⁻¹ * ((p₂ : G) * p₃) := by
        have e : (p : G) * (p₁ * u₁) * x₀ * (x : G)⁻¹ = (p₂ : G) * (p₃ * u₃) := by
          rw [← hl, ← hkf, ← hk]
          group
        calc
          u₁ * x₀ * (x : G)⁻¹ * u₃⁻¹ =
              ((p : G) * p₁)⁻¹ * ((p : G) * (p₁ * u₁) * x₀ * (x : G)⁻¹) * u₃⁻¹ := by group
          _ = ((p : G) * p₁)⁻¹ * ((p₂ : G) * (p₃ * u₃)) * u₃⁻¹ := by rw [e]
          _ = _ := by group
      have h1 := hPU _ (by
          rw [heq]
          exact P.mul_mem (P.inv_mem (P.mul_mem p.2 hp₁)) (P.mul_mem p₂.2 hp₃))
        (U.mul_mem (U.mul_mem (U.mul_mem hu₁ hx₀U) (U.inv_mem hxU)) (U.inv_mem hu₃))
      have hxx : x₀ * (x : G)⁻¹ = u₁⁻¹ * u₃ := by
        calc
          x₀ * (x : G)⁻¹ = u₁⁻¹ * (u₁ * x₀ * (x : G)⁻¹ * u₃⁻¹) * u₃ := by group
          _ = u₁⁻¹ * u₃ := by rw [h1]; group
      apply Subtype.ext
      exact hT x x.2 x₀ hx₀ (by rw [hxx]; exact L.mul_mem (L.inv_mem hu₁L) hu₃L)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · have h0 : Induction.eval P σ f y = 0 := by
      by_contra hne
      obtain ⟨p, hp, x, hx, l, hl, rfl⟩ := hsupp y hne
      exact hy ⟨x, hx, ⟨p, hp⟩, ⟨l, hl⟩, rfl⟩
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro x _
    apply cellFunction_eq_zero
    rintro ⟨p₂, k, hk⟩
    apply hy
    refine ⟨x, x.2, p₂, k, ?_⟩
    calc
      y = y * (x : G)⁻¹ * x := by group
      _ = _ := by rw [hk]; group

/-- **Finite open-cell decomposition.** When `P \ G` is compact, an induced function
supported in the open cell `P U` is supported in finitely many cosets `P L x`, with `x ∈ U`
in distinct right `L`-cosets and `f` left `L`-invariant at each `x`, for a factored compact
open level `L`. -/
theorem exists_oppositeCellDecomposition (A : SmoothRep.{0, u, w} ℂ M)
    [CompactSpace (Induction.LeftQuotient P)]
    (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
      IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W)
    (f : (normalizedInductionFunctor h hN).obj A)
    (hf : ∀ g : G, Induction.eval P (inducingRepresentation h hN A) f g ≠ 0 →
      ∃ p ∈ P, ∃ u ∈ U, g = p * u) :
    ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ IsOppositeCellLevel P U L ∧
      ∃ T : Finset G, (∀ x ∈ T, x ∈ U) ∧ (∀ x ∈ T, ∀ y ∈ T, y * x⁻¹ ∈ L → x = y) ∧
        (∀ y : G, Induction.eval P (inducingRepresentation h hN A) f y ≠ 0 →
          ∃ p ∈ P, ∃ x ∈ T, ∃ l ∈ L, y = p * (l * x)) ∧
        (∀ x ∈ T, ∀ l ∈ L, Induction.eval P (inducingRepresentation h hN A) f (l * x) =
          Induction.eval P (inducingRepresentation h hN A) f x) := by
  classical
  let σ := inducingRepresentation h hN A
  -- a level of right invariance of `f`
  obtain ⟨W, hW⟩ : ∃ W : OpenSubgroup G, ∀ k ∈ W, ∀ y : G,
      Induction.eval P σ f (y * k) = Induction.eval P σ f y := by
    obtain ⟨W, hW⟩ := (show Induction.SmoothFunctions P σ from f).property
    exact ⟨W, fun k hk y =>
      congrArg (fun F : Induction.EquivariantFunctions P σ => F.1 y) (hW ⟨k, hk⟩)⟩
  -- at each point `x`, a factored level of left invariance at `x`
  have hconj : ∀ x : G, ∃ C : OpenSubgroup G, IsCompact (C : Set G) ∧
      IsOppositeCellLevel P U C ∧ ∀ l ∈ C, x⁻¹ * l * x ∈ W := by
    intro x
    obtain ⟨C, hC, hCf, hCle⟩ :=
      hcof (W.comap (MulAut.conj x⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj x⁻¹))
    refine ⟨C, hC, hCf, fun l hl => ?_⟩
    have hl' := hCle hl
    simpa using hl'
  choose C hCc hCf hCW using hconj
  have hinvC : ∀ x : G, ∀ l ∈ C x,
      Induction.eval P σ f (l * x) = Induction.eval P σ f x := by
    intro x l hl
    have e : l * x = x * (x⁻¹ * l * x) := by group
    exact (congrArg (Induction.eval P σ f) e).trans (hW _ (hCW x l hl) x)
  -- finitely many translated cells cover the compact projected support
  have hS : IsCompact (Induction.quotientSupport P (Induction.eval P σ f)) :=
    (Induction.isClosed_quotientSupport P σ f).isCompact
  obtain ⟨t, htcov⟩ := hS.elim_finite_subcover
    (fun v : U => Induction.quotientMap P '' ((fun y => y * (v : G)) '' (C v : Set G)))
    (fun v => (QuotientIntegration.leftQuotient_isOpenQuotientMap P).isOpenMap _
      (isOpenMap_mul_right (v : G) _ (C v).isOpen))
    (by
      intro q hq
      obtain ⟨g, hg, rfl⟩ : q ∈ Induction.quotientMap P '' Function.support
          (Induction.eval P σ f) := hq
      obtain ⟨p, hp, u, hu, rfl⟩ := hf g hg
      refine Set.mem_iUnion.mpr ⟨⟨u, hu⟩, ⟨u, ⟨1, (C u).one_mem, one_mul u⟩, ?_⟩⟩
      exact (Induction.quotientMap_eq_iff P _ _).mpr (by simpa using hp))
  have hcell : ∀ x : G, x ∈ U → Induction.eval P σ f x ≠ 0 →
      ∃ v ∈ t, ∃ w ∈ C v, x = w * v := by
    intro x hxU hx
    have hxS : Induction.quotientMap P x ∈
        Induction.quotientSupport P (Induction.eval P σ f) :=
      show Induction.quotientMap P x ∈ Induction.quotientMap P '' Function.support
        (Induction.eval P σ f) from Set.mem_image_of_mem _ hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp (htcov hxS)
    obtain ⟨_, ⟨k, hk, rfl⟩, hq⟩ := hxv
    have hp : x * ((k : G) * (v : G))⁻¹ ∈ P := (Induction.quotientMap_eq_iff P _ _).mp hq
    obtain ⟨p', hp', w, hwU, hwC, rfl⟩ := hCf v k hk
    have hz : x * (w * (v : G))⁻¹ = (x * (p' * w * (v : G))⁻¹) * p' := by group
    have h1 := hPU _ (by rw [hz]; exact P.mul_mem hp hp')
      (U.mul_mem hxU (U.inv_mem (U.mul_mem hwU v.2)))
    refine ⟨v, hv, w, hwC, ?_⟩
    calc
      x = x * (w * (v : G))⁻¹ * (w * (v : G)) := by group
      _ = w * v := by rw [h1, one_mul]
  -- a common factored level below all the cell levels
  obtain ⟨L, hL, hLf, hLle⟩ := hcof (t.inf fun v => C v)
  have hLC : ∀ v ∈ t, ∀ l ∈ L, l ∈ C v := fun v hv l hl =>
    (hLle.trans (Finset.inf_le (f := fun v : U => C v) hv)) hl
  have hinvL : ∀ x : G, x ∈ U → Induction.eval P σ f x ≠ 0 → ∀ l ∈ L,
      Induction.eval P σ f (l * x) = Induction.eval P σ f x := by
    intro x hxU hx l hl
    obtain ⟨v, hv, w, hw, rfl⟩ := hcell x hxU hx
    have e : l * (w * (v : G)) = (l * w) * v := (mul_assoc _ _ _).symm
    exact (congrArg (Induction.eval P σ f) e).trans
      ((hinvC v (l * w) ((C v).mul_mem (hLC v hv l hl) hw)).trans (hinvC v w hw).symm)
  -- finitely many `L`-cosets meet the support in the open cell
  let S' : Set G := {x | x ∈ U ∧ Induction.eval P σ f x ≠ 0}
  let F : Set (Induction.LeftQuotient L.toSubgroup) := Induction.quotientMap L.toSubgroup '' S'
  have := Induction.discreteTopology_leftQuotient L.toSubgroup L.isOpen
  have hFfin : F.Finite := by
    refine (Set.Finite.biUnion t.finite_toSet fun v _ =>
      (((hCc v).image (continuous_mul_const (v : G))).image
        (QuotientIntegration.leftQuotient_isOpenQuotientMap L.toSubgroup).continuous).finite_of_discrete).subset
      ?_
    rintro _ ⟨x, ⟨hxU, hx⟩, rfl⟩
    obtain ⟨v, hv, w, hw, rfl⟩ := hcell x hxU hx
    exact Set.mem_biUnion (Finset.mem_coe.mpr hv) ⟨w * v, ⟨w, hw, rfl⟩, rfl⟩
  have hrep : ∀ q ∈ F, ∃ x, x ∈ S' ∧ Induction.quotientMap L.toSubgroup x = q :=
    fun q hq => hq
  choose! rep hrepS hrepq using hrep
  let T : Finset G := hFfin.toFinset.image rep
  have hTS : ∀ x ∈ T, x ∈ S' := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact hrepS q (hFfin.mem_toFinset.mp hq)
  have hT : ∀ x ∈ T, ∀ y ∈ T, y * x⁻¹ ∈ L → x = y := by
    intro x hx y hy hxy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
    have hqq := (Induction.quotientMap_eq_iff L.toSubgroup _ _).mpr hxy
    rw [hrepq q (hFfin.mem_toFinset.mp hq), hrepq q' (hFfin.mem_toFinset.mp hq')] at hqq
    rw [hqq]
  have hsupp : ∀ y : G, Induction.eval P (inducingRepresentation h hN A) f y ≠ 0 →
      ∃ p ∈ P, ∃ x ∈ T, ∃ l ∈ L, y = p * (l * x) := by
    intro y hy
    obtain ⟨p, hp, u, hu, rfl⟩ := hf y hy
    have hu0 : Induction.eval P σ f u ≠ 0 := fun h0 =>
      hy ((Induction.eval_covariant P σ f ⟨p, hp⟩ u).trans
        ((congrArg (σ ⟨p, hp⟩) h0).trans (map_zero _)))
    have huF : Induction.quotientMap L.toSubgroup u ∈ F := ⟨u, ⟨hu, hu0⟩, rfl⟩
    refine ⟨p, hp, rep (Induction.quotientMap L.toSubgroup u),
      Finset.mem_image_of_mem _ (hFfin.mem_toFinset.mpr huF),
      u * (rep (Induction.quotientMap L.toSubgroup u))⁻¹, ?_, by group⟩
    exact (Induction.quotientMap_eq_iff L.toSubgroup _ _).mp (hrepq _ huF)
  have hinvT : ∀ x ∈ T, ∀ l ∈ L, Induction.eval P (inducingRepresentation h hN A) f (l * x) =
      Induction.eval P (inducingRepresentation h hN A) f x :=
    fun x hx l hl => hinvL x (hTS x hx).1 (hTS x hx).2 l hl
  exact ⟨L, hL, hLf, T, fun x hx => (hTS x hx).1, hT, hsupp, hinvT⟩

end Cells

variable (μ : Measure U) [μ.IsHaarMeasure] [μ.Regular]
  (hproj : Continuous h.projection)
  (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
  (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
    IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W)
  (hmod : ∀ m : M,
      ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter N hN P h.le_normalizer
        ⟨m, h.levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M hMU) m :
        ℂˣ) : ℂ) = 1)

/-- **The open-cell unit.** With the opposite modulus balance, the volume-normalized
classes of open-cell functions form a natural transformation from the identity to
normalized induction from `P` followed by normalized Jacquet restriction along `U`. -/
def oppositeCellUnit :
    𝟭 (SmoothRep.{0, u, max u w} ℂ M) ⟶
      normalizedInductionFunctor.{u, max u w} h hN ⋙ normalizedJacquetFunctor U M hU hMU where
  app A := SmoothRep.ofHom
    (oppositeCellClassIntertwining.{u, max u w} h hN hU hMU A μ hproj hPU hcof hmod)
  naturality A B f := by
    apply SmoothRep.hom_ext'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro t
    obtain ⟨W, hW⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hN) hproj A t
    obtain ⟨K, hK, hfac, hKW⟩ := hcof W
    have ht := hW K hKW
    have hft := hom_mem_fixed_conjOpenSubgroup (h := h) (hN := hN) (A := A) (B := B) f K ht
    change oppositeCellClassIntertwining.{u, max u w} h hN hU hMU B μ hproj hPU hcof hmod
        (SmoothRep.hom f t) =
      SmoothRep.hom ((normalizedJacquetFunctor U M hU hMU).map
        ((normalizedInductionFunctor.{u, max u w} h hN).map f))
        (oppositeCellClassIntertwining.{u, max u w} h hN hU hMU A μ hproj hPU hcof hmod t)
    rw [oppositeCellClassIntertwining_apply h hN hU hMU A μ hproj hPU hcof hmod K hK hfac t ht,
      oppositeCellClassIntertwining_apply h hN hU hMU B μ hproj hPU hcof hmod K hK hfac _ hft,
      ← map_cellFunction f K hK t ht hft]
    exact (map_smul (SmoothRep.hom ((normalizedJacquetFunctor U M hU hMU).map
      ((normalizedInductionFunctor.{u, max u w} h hN).map f))) (oppositeCellVolume μ K)⁻¹
      (Jacquet.Localization.mk ((normalizedInductionFunctor h hN).obj A).representation U 1
        (cellFunction h hN A K hK t ht))).symm

/-- The component of the open-cell unit at `A`, evaluated at a vector fixed by `P ∩ K` for
a factored compact open `K`, is the class of the open-cell function of level `K` divided by
the volume of `K ∩ U`. -/
theorem oppositeCellUnit_app_apply (A : SmoothRep.{0, u, max u w} ℂ M)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hfac : IsOppositeCellLevel P U K) (t : A)
    (ht : t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup) :
    SmoothRep.hom ((oppositeCellUnit h hN hU hMU μ hproj hPU hcof hmod).app A) t =
      (oppositeCellVolume μ K)⁻¹ • Jacquet.Localization.mk
        ((normalizedInductionFunctor h hN).obj A).representation U 1
        (cellFunction h hN A K hK t ht) :=
  oppositeCellClassIntertwining_apply h hN hU hMU A μ hproj hPU hcof hmod K hK hfac t ht

/-- **Range of the open-cell unit.** When `P \ G` is compact, the Jacquet class of every
induced function supported in the open cell `P U` is in the range of the open-cell unit. -/
theorem oppositeCellUnit_range (A : SmoothRep.{0, u, max u w} ℂ M)
    [CompactSpace (Induction.LeftQuotient P)]
    (f : (normalizedInductionFunctor.{u, max u w} h hN).obj A)
    (hf : ∀ g : G, Induction.eval P (inducingRepresentation h hN A) f g ≠ 0 →
      ∃ p ∈ P, ∃ u ∈ U, g = p * u) :
    ∃ x : A, SmoothRep.hom ((oppositeCellUnit h hN hU hMU μ hproj hPU hcof hmod).app A) x =
      Jacquet.Localization.mk ((normalizedInductionFunctor h hN).obj A).representation U 1 f := by
  obtain ⟨L, hL, hLf, T, hTU, hT, hsupp, hinvT⟩ :=
    exists_oppositeCellDecomposition A hPU hcof f hf
  have hdec := eq_sum_translate_cellFunction A hPU L hL hLf T hTU hT f hsupp hinvT
  have hne := oppositeCellVolume_ne_zero hU μ L hL
  have hΦ : ∀ x : T,
      SmoothRep.hom ((oppositeCellUnit h hN hU hMU μ hproj hPU hcof hmod).app A)
        (oppositeCellVolume μ L • Induction.eval P (inducingRepresentation h hN A) f x) =
      Jacquet.Localization.mk ((normalizedInductionFunctor h hN).obj A).representation U 1
        (cellFunction h hN A L hL (Induction.eval P (inducingRepresentation h hN A) f x)
          (eval_mem_fixed_of_forall_mul A L f x (hinvT x x.2))) := by
    intro x
    have hfx := eval_mem_fixed_of_forall_mul A L f x (hinvT x x.2)
    have hcfx := Submodule.smul_mem _ (oppositeCellVolume μ L) hfx
    rw [oppositeCellUnit_app_apply h hN hU hMU μ hproj hPU hcof hmod A L hL hLf _ hcfx,
      cellFunction_smul h hN A L hL _ (oppositeCellVolume μ L) hfx hcfx, map_smul]
    exact inv_smul_smul₀ hne _
  have hmk : ∀ x : T,
      Jacquet.Localization.mk ((normalizedInductionFunctor h hN).obj A).representation U 1
        (((normalizedInductionFunctor h hN).obj A).representation (x : G)⁻¹
          (cellFunction h hN A L hL (Induction.eval P (inducingRepresentation h hN A) f x)
            (eval_mem_fixed_of_forall_mul A L f x (hinvT x x.2)))) =
      Jacquet.Localization.mk ((normalizedInductionFunctor h hN).obj A).representation U 1
        (cellFunction h hN A L hL (Induction.eval P (inducingRepresentation h hN A) f x)
          (eval_mem_fixed_of_forall_mul A L f x (hinvT x x.2))) := fun x =>
    (Jacquet.Localization.mk_apply_subgroup
      ((normalizedInductionFunctor h hN).obj A).representation U 1
      ⟨(x : G)⁻¹, U.inv_mem (hTU x x.2)⟩ _).trans (one_smul ℂ _)
  refine ⟨∑ x : T, oppositeCellVolume μ L • Induction.eval P (inducingRepresentation h hN A) f x,
    ?_⟩
  refine (map_sum _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (Jacquet.Localization.mk
    ((normalizedInductionFunctor h hN).obj A).representation U 1) hdec).symm
  refine Eq.trans ?_ (map_sum _ _ _).symm
  exact Finset.sum_congr rfl fun x _ => (hΦ x).trans (hmk x).symm

end Langlands.Aubert.General
