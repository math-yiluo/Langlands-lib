import Langlands.Endoscopy.SimultaneousTransfer.OrbitWeights
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The full twisted centralizer of a common regular point lies in the Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u

namespace LeviCentralizerProof

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
local notation "𝕊" => Spec (CommRingCat.of F)
set_option quotPrecheck false in
local notation "𝕋" => (Gm 𝕊).toGrp
local notation "bF" => toAlgebraicClosure F
local notation "BC" => GroupScheme.baseChange bF

/-- A square for an isomorphism gives the square for its inverse. -/
theorem inv_square {H : GroupScheme 𝕊} {i : H ⟶ G} {σM : H ≅ H} {τ : G ≅ G}
    (h : σM.hom ≫ i = i ≫ τ.hom) : σM.inv ≫ i = i ≫ τ.inv := by
  rw [← cancel_mono τ.hom, Category.assoc, ← h, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- An automorphism of `G` preserving a Levi factor and a radical factor preserves the
image of their product. -/
theorem mapsRange {P U : GroupScheme 𝕊} (l : M ⟶ P) (r : U ⟶ P) (i : P ⟶ G)
    [IsIso (subgroupMultiplication l r)] {σM : M ≅ M} {σU : U ≅ U} {τ : G ≅ G}
    (hl : σM.hom ≫ l ≫ i = (l ≫ i) ≫ τ.hom) (hr : σU.hom ≫ r ≫ i = (r ≫ i) ≫ τ.hom)
    {T : Over 𝕊} {x : T ⟶ G.X} (hx : x ∈ (SubgroupFunctor.range i).carrier T) :
    x ≫ τ.hom.hom.hom ∈ (SubgroupFunctor.range i).carrier T := by
  obtain ⟨p, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  let y := leviComponent l r p
  let z := radicalComponent l r p
  refine SubgroupFunctor.mem_range.mpr ⟨((y ≫ σM.hom.hom.hom) ≫ l.hom.hom) *
    ((z ≫ σU.hom.hom.hom) ≫ r.hom.hom), ?_⟩
  have hp : (y ≫ l.hom.hom) * (z ≫ r.hom.hom) = p := leviComponent_mul_radicalComponent l r p
  rw [← hp]
  simp only [MonObj.mul_comp, Category.assoc, ← Grp.comp_hom_hom, hl, hr]

/-- Under the same hypotheses, the automorphism carries a cocharacter defining the parabolic
to another cocharacter defining it. -/
theorem sameParabolic {P U : GroupScheme 𝕊} (l : M ⟶ P) (r : U ⟶ P) (i : P ⟶ G)
    [IsIso (subgroupMultiplication l r)] {σM : M ≅ M} {σU : U ≅ U} {τ : G ≅ G}
    (hl : σM.hom ≫ l ≫ i = (l ≫ i) ≫ τ.hom) (hr : σU.hom ≫ r ≫ i = (r ≫ i) ≫ τ.hom)
    (χ : 𝕋 ⟶ G) (hP : SubgroupFunctor.range i = Dynamic.parabolic χ) :
    SubgroupFunctor.range i = Dynamic.parabolic (χ ≫ τ.hom) := by
  apply le_antisymm
  · intro T x hx
    have hy := mapsRange l r i (σM := σM.symm) (σU := σU.symm) (τ := τ.symm)
      (inv_square hl) (inv_square hr) hx
    rw [hP] at hy
    have h := Dynamic.parabolic_le_comap χ τ.hom T hy
    change (x ≫ τ.inv.hom.hom) ≫ τ.hom.hom.hom ∈ (Dynamic.parabolic (χ ≫ τ.hom)).carrier T at h
    simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] using h
  · intro T x hx
    have h := Dynamic.parabolic_le_comap (χ ≫ τ.hom) τ.inv T hx
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hP] at h
    have hy := mapsRange l r i hl hr (x := x ≫ τ.inv.hom.hom) h
    simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] using hy

/-- A central cocharacter has a finite orbit under an automorphism of finite geometric outer
order: after base change to an algebraic closure, a power of the automorphism is inner. -/
theorem periodic (β : M ≅ M) (hb : FiniteGeometricOuterOrder β)
    (ψ : 𝕋 ⟶ M) (hψ : IsCentral ψ) :
    ∃ k : ℕ, 0 < k ∧ (fun f => f ≫ β.hom)^[k] ψ = ψ := by
  obtain ⟨k, hk, t, ht⟩ := hb
  refine ⟨k, hk, ?_⟩
  apply (BC).map_injective
  have eq (n : ℕ) : (BC).map ((fun f => f ≫ β.hom)^[n] ψ) = (BC).map ψ ≫
      ((fun e => e ≪≫ (BC).mapIso β)^[n] (Iso.refl _)).hom := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Functor.map_comp, ih, Iso.trans_hom, Category.assoc]; rfl
  rw [eq, show (fun e => e ≪≫ (BC).mapIso β)^[k] (Iso.refl _) = _ from ht]
  exact (hψ.baseChange bF).comp_innerIso_hom t

open CommGroupScheme in
/-- Moving a finite sum of cocharacters of a split torus by an automorphism. -/
theorem sum_shift {A : CommGroupScheme 𝕊} (a : A.toGrp ⟶ M) (β : M ≅ M)
    (ν : ℕ → cocharacterLattice A)
    (h : ∀ n, groupHom (ν n) ≫ a ≫ β.hom = groupHom (ν (n+1)) ≫ a) (k : ℕ) :
    groupHom (∑ n ∈ Finset.range k, ν n) ≫ a ≫ β.hom =
      groupHom (∑ n ∈ Finset.range k, ν (n+1)) ≫ a := by
  apply GroupScheme.hom_ext_points
  intro T x
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Grp.comp_hom_hom,
      ← Category.assoc, comp_groupHom_zero, MonObj.one_comp]
  | succ k ih =>
    have hk := congrArg (fun f : 𝕋 ⟶ M => x ≫ f.hom.hom) (h k)
    simp only [Finset.sum_range_succ, Grp.comp_hom_hom, ← Category.assoc,
      comp_groupHom_add, MonObj.mul_comp] at ih hk ⊢
    rw [ih, hk]

/-- Cocharacters of a split torus with a common dynamic parabolic have that parabolic for
their sum, by the sign criterion on relative roots. -/
theorem sum_parabolic {A : CommGroupScheme 𝕊} (i : A.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hA : IsSplitTorus A.toGrp) (ν : ℕ → cocharacterLattice A)
    (P : SubgroupFunctor G)
    (h : ∀ n, P = Dynamic.parabolic (CommGroupScheme.groupHom (ν n) ≫ i))
    (k : ℕ) (hk : 0 < k) :
    P = Dynamic.parabolic (CommGroupScheme.groupHom (∑ n ∈ Finset.range k, ν n) ≫ i) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have crit := RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected hA i
  rw [h 0]
  apply le_antisymm
  · apply (crit _ _).mpr
    intro c hc hz
    rw [map_sum]
    exact Finset.sum_nonneg fun n _ => (crit (ν 0) (ν n)).mp (by rw [← h, ← h]) c hc hz
  · apply (crit _ _).mpr
    intro c hc hz
    rw [map_sum] at hz
    by_contra hn
    exact (not_lt_of_ge hz) (Finset.sum_neg (fun n _ => lt_of_not_ge fun he =>
      hn ((crit (ν n) (ν 0)).mp (by rw [← h, ← h]) c hc he)) (Finset.nonempty_range_iff.mpr hk.ne'))

end LeviCentralizerProof

open scoped PointInstances
open LeviCentralizerProof

namespace LeviCoordinates

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)

open CommGroupScheme in
/-- A central cocharacter of the Levi, fixed by `β`, whose image in `G` defines the parabolic:
sum one orbit of a central cocharacter defining the parabolic, inside a split component. -/
theorem exists_invariantCocharacter :
    ∃ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M, IsCentral ψ ∧ ψ ≫ β.hom = ψ ∧
      (Dynamic.parabolic (ψ ≫ L.levi ≫ L.incl)).IsRepresentedBy L.incl := by
  classical
  have : IsAffineHom M.X.hom := L.rational.isConnectedReductive.isAffineHom
  have : IsIso (subgroupMultiplication L.levi L.radical) := L.decomposition
  have hm := L.parabolic.isClosedSubgroup.mono_overHom
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G L.reductive L.P L.incl
    L.parabolic.isClosedSubgroup).mp L.parabolic
  obtain ⟨ψ, hψ, hp⟩ := L.rational.exists_centralCocharacter_of_dynamicParabolic
    L.reductive χ ⟨hm, hχ⟩
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F M L.rational.isConnectedReductive).1
  let f : ℕ → ((Gm (Spec (CommRingCat.of F))).toGrp ⟶ M) := fun n => (fun u => u ≫ β.hom)^[n] ψ
  have fs (n : ℕ) : f (n+1) = f n ≫ β.hom := Function.iterate_succ_apply' _ _ _
  have hc (n : ℕ) : IsCentral (f n) := by
    induction n with
    | zero => exact hψ
    | succ n ih => rw [fs]; exact ih.comp_iso β
  have hf (n : ℕ) : ∃ v : cocharacterLattice A, groupHom v ≫ a = f n := by
    obtain ⟨v, hv⟩ := ha.exists_factor isSplitTorus_gm (hc n)
    exact ⟨Additive.ofMul v, hv⟩
  choose ν hν using hf
  have step (n : ℕ) : groupHom (ν n) ≫ a ≫ β.hom = groupHom (ν (n+1)) ≫ a := by
    rw [← Category.assoc, hν, hν, fs]
  obtain ⟨k, hk, hper⟩ := periodic β L.leviOrder ψ hψ
  have he : ν k = ν 0 := by
    have : Mono a.hom.hom := ha.1.1.2.mono_overHom
    have hv : groupHom (ν k) ≫ a = groupHom (ν 0) ≫ a := by rw [hν, hν]; exact hper
    apply CommGroupScheme.hom_ext_points
    intro T x
    rw [← cancel_mono a.hom.hom, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, hv]
  have hsum : (∑ n ∈ Finset.range k, ν (n+1)) = ∑ n ∈ Finset.range k, ν n := by
    apply add_right_cancel (b := ν 0)
    rw [← Finset.sum_range_succ' ν, Finset.sum_range_succ, he]
  refine ⟨groupHom (∑ n ∈ Finset.range k, ν n) ≫ a, ha.1.2.comp _, ?_, hm, ?_⟩
  · rw [Category.assoc, sum_shift a β ν step k, hsum]
  · have hs := L.square 1
    rw [L.origin, map_one, one_mul] at hs
    have hp' (n : ℕ) :
        SubgroupFunctor.range L.incl = Dynamic.parabolic (f n ≫ L.levi ≫ L.incl) := by
      induction n with
      | zero => exact hp.2
      | succ n ih =>
        rw [fs, Category.assoc, L.twist, ← Category.assoc]
        exact sameParabolic L.levi L.radical L.incl L.twist hs _ ih
    rw [Category.assoc]
    apply sum_parabolic (a ≫ L.levi ≫ L.incl) L.reductive ha.1.1.1 ν _ _ k hk
    intro n
    rw [← Category.assoc, hν]
    exact hp' n

/-- The automorphism at `j(y)` restricts on the Levi to the automorphism at `y`. -/
theorem leviSquare (y : rationalPoints M) :
    (adjointAt β y).hom ≫ L.levi ≫ L.incl =
      (L.levi ≫ L.incl) ≫ (adjointAt α (L.chart.j y)).hom := by
  rw [L.origin, L.points, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, innerIso_hom_comp, ← Category.assoc, L.twist, innerIso_mul_hom]
  simp only [adjointAt, Iso.trans_hom, Category.assoc]
  rfl

/-- The Levi is a closed subgroup of the ambient group. -/
theorem leviClosed : IsClosedSubgroup (L.levi ≫ L.incl) :=
  L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup

/-- A cocharacter of the Levi defining the parabolic has the Levi as its centralizer. -/
theorem leviRepresents (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M)
    (hp : (Dynamic.parabolic (χ ≫ L.levi ≫ L.incl)).IsRepresentedBy L.incl) :
    (Dynamic.centralizer (χ ≫ L.levi ≫ L.incl)).IsRepresentedBy (L.levi ≫ L.incl) :=
  ⟨(leviClosed L).mono_overHom,
    (L.rational.centralizer_eq_of_dynamicParabolic L.reductive χ hp).symm⟩

/-- The chart intertwines twisted conjugation in the Levi and in the ambient space. -/
theorem j_conj (m y : rationalPoints M) :
    L.chart.j ((rationalTwist β).conj m y) =
      (rationalTwist α).conj (L.chart.i m) (L.chart.j y) := by
  unfold TwistedSpace.conj
  rw [L.chart.right, L.chart.left, map_inv]

/-- The chart of the twisted spaces is injective. -/
theorem j_injective : Function.Injective L.chart.j := by
  intro x y h
  rw [L.origin, L.origin] at h
  exact L.chart.inj (mul_right_cancel h)

/-- **The full twisted centralizers agree at a common regular point.** -/
theorem centralizer_map_eq [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] (p : L.regular) :
    ((rationalTwist β).centralizer p.val.val).map L.chart.i.toMonoidHom =
      (rationalTwist α).centralizer (L.ambient p).val := by
  apply le_antisymm
  · rintro _ ⟨m, hm, rfl⟩
    change (rationalTwist α).conj (L.chart.i m) (L.chart.j p.val.val) = L.chart.j p.val.val
    rw [← j_conj]
    exact congrArg L.chart.j hm
  · intro x hx
    change x ∈ (rationalTwist α).centralizer (L.chart.j p.val.val) at hx
    have hx' := hx
    obtain ⟨R⟩ := p.property
    have hr := (schemeCentralizer G α _ R.Z R.i R.represents).1
    rw [← hr] at hx
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨ψ, hc, he, hp⟩ := exists_invariantCocharacter L
    have hs : (ψ ≫ L.levi ≫ L.incl) ≫ (adjointAt α (L.chart.j p.val.val)).hom =
        ψ ≫ L.levi ≫ L.incl := by
      have hs' : ψ ≫ (adjointAt β p.val.val).hom = ψ := by
        rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
      rw [Category.assoc, ← leviSquare L p.val.val, ← Category.assoc, hs']
    have hle : SubgroupFunctor.range (ψ ≫ L.levi ≫ L.incl) ≤
        endomorphismFixedSubgroup (adjointAt α (L.chart.j p.val.val)).hom :=
      (range_le_endomorphismFixedSubgroup_iff _ _).mpr hs
    have hχ : R.represents.liftOfLE _ hle ≫ R.i = ψ ≫ L.levi ≫ L.incl :=
      R.represents.liftOfLE_comp _ hle
    have hmem : rationalPoints.map R.i a ∈
        (Dynamic.centralizer (ψ ≫ L.levi ≫ L.incl)).carrier (Over.mk (𝟙 _)) := by
      rw [← torusCentralizer_gm_eq_dynamicCentralizer, ← hχ]
      intro V b t
      let : IsCommMonObj R.Z.X := R.commutative
      rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
      change ((b ≫ a) ≫ R.i.hom.hom) * ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫
        R.i.hom.hom) = ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫ R.i.hom.hom) *
          ((b ≫ a) ≫ R.i.hom.hom)
      rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
    rw [← (leviRepresents L ψ hp).2] at hmem
    obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hmem
    have hi : L.chart.i m = rationalPoints.map R.i a := by
      rw [L.points, rationalPoints.map_apply]
      exact hm
    refine ⟨m, ?_, hi⟩
    apply j_injective L
    rw [j_conj, hi]
    exact hx'

end LeviCoordinates

/-- At a point strongly regular both in the twisted Levi and in the ambient twisted space, the
full twisted centralizer in the ambient group is the image of the full twisted centralizer in
the Levi. The inclusion into the Levi follows Mœglin–Waldspurger, vol. 1, I.3.1(9)–(10). -/
theorem leviCentralizer : LeviCentralizerStatement.{u} :=
  fun _ _ _ _ _ _ _ _ L p => L.centralizer_map_eq p

end Langlands.Endoscopy.SimultaneousTransfer
