import Langlands.Representation.CuspidalInduction.GenericShift
import Langlands.Representation.CuspidalInduction.LiftAlong

/-! The positive weak group can be transported solely from the strict
filtration. The strengthened segment product works for every section. -/
noncomputable section
namespace CuspidalInduction
open scoped NNReal
universe u
section
variable {G T : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) {r : ℝ≥0} {H J : Subgroup G}

theorem DepthGeometry.move_weak (g : G) (x : T) (hr : 0 < r) :
    MovesGroup g (D.J x r) (D.J (g • x) r) := by
  obtain ⟨s,hs,eq⟩ := D.weak_as_strict x hr
  obtain ⟨t,ht,eq'⟩ := D.weak_as_strict (g • x) hr
  have atLeft (x : T) (a b : ℝ≥0) (hab : a ≤ b) (lt : b < r)
      (he : D.K x a = D.J x r) : D.K x b = D.J x r :=
    le_antisymm ((D.antitone x hab).trans he.le)
      (fun k hk => (D.strict x b k).mpr ⟨r,lt,hk⟩)
  have h := D.conj g x (max s t)
  rw [atLeft x s _ (le_max_left _ _) (max_lt hs ht) eq,
    atLeft _ t _ (le_max_right _ _) (max_lt hs ht) eq'] at h
  exact h

theorem DepthGeometry.Shift.move {x : T} (h : D.Shift x r H) (hr : 0 < r) (g : G)
    (m : ∀ a ∈ H, g*a*g⁻¹ ∈ J) : D.Shift (g • x) r J := by
  obtain ⟨y,prod⟩ := h
  refine ⟨g • y,fun k hk => ?_⟩
  obtain ⟨a,ha,b,hb,e⟩ := prod _ (((D.move_weak g y hr).inv k).mp hk)
  refine ⟨_,⟨(D.move_weak g x hr a).mp ha.1,m a ha.2⟩,_,(D.conj g x r b).mp hb,?_⟩
  calc
    _ = g*(a*b)*g⁻¹ := by group
    _ = k := by rw [e];group

omit [TopologicalSpace G] in
theorem Along.move {A B C A' B' C' : Subgroup G}
    {g : G} (p : Along A B C) (a : MovesGroup g A A') (b : MovesGroup g B B')
    (c : MovesGroup g C C') : Along A' B' C' := by
  constructor
  intro k hk
  obtain ⟨v,hv,m,hm,n,hn,e⟩ := p.factor _ ((b.inv k).mp hk)
  refine ⟨_,(c v).mp hv,_,((a.inf c) m).mp hm,_,(a n).mp hn,?_⟩
  calc
    _ = g*(v*m*n)*g⁻¹ := by group
    _ = k := by rw [e];group

end
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Filter Topology
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {Z : P.CentralizerFiltration}
    (ex : Exchange Z)
    [TopologicalSpace (rationalPoints G)] [TopologicalSpace P.ReducedBuilding]
    (D : DepthGeometry (rationalPoints G) P.ReducedBuilding)
    (weak : ∀ x r, D.J (P.apartmentMap x) r = Z.moyPrasad x r)
include ex weak

theorem Exchange.building_along (g : rationalPoints G) (x z : P.Apartment)
    (r : ℝ≥0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let K := fun y => D.K (g • P.apartmentMap y) r
    let M := K (AffineMap.lineMap x z t)
    Along (K x ⊓ M) M (K z ⊓ M) := by
  let y := AffineMap.lineMap x z t
  have e := ex.along y r (z -ᵥ x) ht.1 (sub_nonneg.mpr ht.2)
  dsimp only [y] at e
  rw [AffineMap.lineMap_apply,smul_neg,neg_vadd_vadd,← add_vadd,← add_smul,
    sub_add_cancel,one_smul,vsub_vadd] at e
  have tr (a : P.Apartment) :
      MovesGroup g (Z.moyPrasadPlus a r) (D.K (g • P.apartmentMap a) r) := by
    rw [← strict_chart D weak]
    exact D.conj g _ _
  exact e.move ((tr x).inf (tr y)) (tr y) ((tr z).inf (tr y))

theorem Exchange.displace
    (lim : ∀ x : P.Apartment, ∀ v : TranslationSpace P.i,
      Tendsto (fun t : ℝ => P.apartmentMap (t • v +ᵥ x)) (𝓝[>] 0) (𝓝 (P.apartmentMap x)))
    (x : P.ReducedBuilding) {r : ℝ≥0} (hr : 0 < r) (H : Subgroup (rationalPoints G))
    (place : ∃ (g : rationalPoints G) (a : P.Apartment) (v : TranslationSpace P.i),
      x = g • P.apartmentMap a ∧
      (∀ u ∈ positive P.i v, g*u*g⁻¹ ∈ H) ∧ (∀ l ∈ middle P.i v, g*l*g⁻¹ ∈ H)) :
    D.Shift x r H := by
  obtain ⟨g,a,v,rfl,hp,hm⟩ := place
  let B := H.comap (MulAut.conj g).toMonoidHom
  have h := ex.shift D weak lim a r hr v B (fun u => hp u) (fun l => hm l)
  exact h.move D hr g (fun _ hi => hi)

end RootMotion
end CuspidalInduction
