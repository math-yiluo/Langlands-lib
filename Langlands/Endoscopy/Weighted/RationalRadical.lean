import Langlands.Endoscopy.Weighted.DynamicRadicalProof
import Langlands.Endoscopy.Weighted.UniformOuterSupportProof
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate

/-! # Contracting radicals in ordinary twisted coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t s
variable {H : Type u} [Group H] [TopologicalSpace H] {X : Type v} [TopologicalSpace X]
  {Z : Type w} [TopologicalSpace Z] {B : TwistedSpace H X} {inc : Z → X}

namespace RationalRadical
section Transport
variable {L : Type t} [Group L] [TopologicalSpace L] (B : TwistedSpace H X) (e : L ≃ₜ* H)

/-- Express the acting group through a continuous multiplicative equivalence,
keeping the same points of the twisted space. -/
def reindex : TwistedSpace L X where
  nonempty := B.nonempty
  left g := B.left (e g)
  right x g := B.right x (e g)
  one_left x := by rw [map_one, B.one_left]
  right_one x := by rw [map_one, B.right_one]
  mul_left g h x := by rw [map_mul, B.mul_left]
  right_mul x g h := by rw [map_mul, B.right_mul]
  commute g x h := B.commute _ _ _
  left_bijective x := (B.left_bijective x).comp e.bijective
  right_bijective x := (B.right_bijective x).comp e.bijective

theorem topological (hB : B.IsTopological) : (reindex B e).IsTopological where
  continuous_left := hB.continuous_left.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  continuous_right := hB.continuous_right.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  open_left x := (hB.open_left x).comp e.toHomeomorph.isOpenMap
  open_right x := (hB.open_right x).comp e.toHomeomorph.isOpenMap

omit [TopologicalSpace X] in
theorem ad (x : X) (g : L) : e ((reindex B e).ad x g) = B.ad x (e g) := by
  apply (B.chart x).injective
  exact (DynamicRadicalProof.left_ad (reindex B e) x g).trans
    (DynamicRadicalProof.left_ad B x (e g)).symm

omit [TopologicalSpace X] in
theorem centralizer (x : X) (g : L) : g ∈ (reindex B e).centralizer x ↔ e g ∈ B.centralizer x := by
  rw [TwistedSpace.mem_centralizer_iff_ad_eq, TwistedSpace.mem_centralizer_iff_ad_eq, ← ad,
    e.injective.eq_iff]

/-- The same radical in the original acting group. -/
def subgroup (N : Subgroup L) : Subgroup H := N.comap e.symm.toMonoidHom

@[simp] theorem mem_subgroup (N : Subgroup L) (g : L) : e g ∈ subgroup e N ↔ g ∈ N := by
  change e.symm (e g) ∈ N ↔ _
  rw [e.symm_apply_apply]

theorem transport {N : Subgroup L} {a : L} (h : ContractingRadical (reindex B e) inc N a) :
    ContractingRadical B inc (subgroup e N) (e a) := by
  constructor
  · exact h.closed.preimage e.symm.continuous
  · let f : subgroup e N ≃ₜ N := e.symm.toHomeomorph.subtype (fun _ => Iff.rfl)
    let j := (Homeomorph.refl Z).prodCongr f
    have he : (fun p : Z × subgroup e N => B.left p.2.val (inc p.1)) =
        (fun p : Z × N => (reindex B e).left p.2.val (inc p.1)) ∘ j := by
      funext p
      change B.left p.2.val (inc p.1) = B.left (e (e.symm p.2.val)) (inc p.1)
      rw [e.apply_symm_apply]
    rw [he]
    exact h.chart.comp j.isClosedEmbedding
  · intro y g hg
    obtain ⟨n, rfl⟩ := e.surjective g
    rw [← ad, mem_subgroup]
    exact h.stable y n ((mem_subgroup e N n).mp hg)
  · exact fun y => (centralizer B e _ _).mp (h.fixed y)
  · intro g hg
    obtain ⟨n, rfl⟩ := e.surjective g
    rw [← map_inv, ← map_mul, ← map_mul, mem_subgroup]
    exact h.normalizes n ((mem_subgroup e N n).mp hg)
  · intro C hC hN W hW
    have sub : e.symm '' C ⊆ (N : Set L) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hN hx
    have ht := (show Continuous e from e.continuous).tendsto (1 : L)
    rw [map_one] at ht
    have hw : e ⁻¹' W ∈ 𝓝 (1 : L) := ht hW
    filter_upwards [h.contracts _ (hC.image e.symm.continuous) sub _ hw] with r hr g hg
    have hn := hr (e.symm g) (Set.mem_image_of_mem _ hg)
    simpa only [Set.mem_preimage, map_mul, map_inv, map_pow, e.apply_symm_apply] using hn

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem transport_isolation {N : Subgroup L} {Y : Type s} {π : Z → Y} {c : Y}
    (h : IsolatedRadical (reindex B e) inc N π c) : IsolatedRadical B inc (subgroup e N) π c := by
  intro y hy
  have ht : Tendsto e.symm (𝓝 (1 : H)) (𝓝 (1 : L)) := by
    simpa only [map_one] using (show Continuous e.symm from e.symm.continuous).tendsto (1 : H)
  filter_upwards [ht.eventually (h y hy)] with n hn hN hfix
  apply e.symm.injective
  rw [map_one]
  apply hn hN
  rw [centralizer, e.apply_symm_apply]
  exact hfix

end Transport
end RationalRadical

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  {θ : G ≅ G} {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}

/-- Coordinates at a rational origin of a twisted Levi. -/
structure RationalRadical (B : TwistedSpace H X) (inc : Z → X)
    (θ : G ≅ G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) where
  e : rationalPoints G ≃ₜ* H
  origin : X
  twist : ∀ g, e (rationalPoints.map θ.hom g) = B.ad origin (e g)
  fixed : χ ≫ θ.hom = χ
  levi : Z ≃ₜ RationalPoint.levi χ
  incl : ∀ z, inc z = B.left (e (levi z).val) origin

namespace RationalRadical
variable (P : RationalRadical B inc θ χ)

/-- The radical subgroup in the group acting on the ordinary space. -/
def radical := subgroup P.e (RationalPoint.unipotent χ)

/-- The point coordinate of an element of the twisted Levi. -/
def coord (z : Z) : rationalPoints G := (P.levi z).val

omit [TopologicalSpace X] [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] in
theorem fixes (z : Z) : χ ≫ (adjointAt θ (P.coord z)).hom = χ := by
  rw [adjointAt, Iso.trans_hom, ← Category.assoc, P.fixed]
  exact Dynamic.comp_innerIso_hom_eq_of_mem_centralizer χ (P.levi z).property

theorem contraction (hB : B.IsTopological) : ∃ a, ContractingRadical B inc P.radical a := by
  have ht (g : rationalPoints G) : rationalPoints.map θ.hom g = (reindex B P.e).ad P.origin g := by
    apply P.e.injective
    rw [ad, P.twist]
  obtain ⟨a, _, ha⟩ := dynamicContractionStatement F G χ (reindex B P.e) P.origin θ inc P.levi
    (topological B P.e hB) ht P.fixed P.incl
  exact ⟨_, transport B P.e ha⟩

omit [TopologicalSpace X] in
theorem isolation [CharZero F] [LocallyOfFiniteType G.X.hom] {Y : Type s} (π : Z → Y) (c : Y)
    (h : ∀ z, π z = c → Equisingular (Dynamic.centralizer χ) (adjointAt θ (P.coord z))) :
    IsolatedRadical B inc P.radical π c := by
  apply transport_isolation B P.e
  apply dynamicIsolationStatement F G χ (reindex B P.e) inc π c
  intro z hz
  refine ⟨_, h z hz, ?_⟩
  intro g hg
  rw [centralizer, TwistedSpace.mem_centralizer_iff_ad_eq, P.incl, DynamicRadicalProof.ad_left] at hg
  change rationalPoints.mapEquiv (adjointAt θ (P.coord z)) g = g
  apply P.e.injective
  rw [mapEquiv_adjointAt_apply, map_mul, map_mul, map_inv]
  change P.e (P.levi z).val * P.e (rationalPoints.map θ.hom g) * (P.e (P.levi z).val)⁻¹ = _
  rw [P.twist, hg]

end RationalRadical
end Langlands.Endoscopy.Weighted.Unramified
