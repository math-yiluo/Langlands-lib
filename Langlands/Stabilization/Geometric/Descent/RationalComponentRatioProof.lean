import Langlands.Stabilization.Geometric.Descent.RationalComponentRatio
import Langlands.GroupScheme.ConnectedTorsionTriviality
import Langlands.GroupScheme.ConnectedKernelGeometry
import Langlands.GroupScheme.KernelRepresentativeTransport
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.Induced
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.BruhatTits.RationalPoints.CentralDerivedTorsion

/-! # The rational component index across a central induced torus quotient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent

namespace RationalComponentRatio

/-- In a group, `g⁻¹ x g x⁻¹ = 1` exactly when `g` and `x` commute. -/
theorem comm_eq_one_iff {M : Type*} [Group M] (g x : M) :
    g⁻¹ * x * g * x⁻¹ = 1 ↔ g * x = x * g := by
  rw [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

theorem toUnit_comp_rational {S : Scheme.{u}} {X : Over S} (x : Over.mk (𝟙 S) ⟶ X) :
    toUnit (Over.mk (𝟙 S)) ≫ x = x := by
  have e0 : toUnit (Over.mk (𝟙 S)) = (𝟙 (Over.mk (𝟙 S)) : _ ⟶ 𝟙_ _) := toUnit_unique _ _
  rw [e0, Category.id_comp]

variable {F : Type u} [Field F]

/-- On rational points the centralizer of `x` is the ordinary centralizer. -/
theorem mem_pointCentralizer_rational {H : GroupScheme (Spec (CommRingCat.of F))}
    (x g : rationalPoints H) :
    g ∈ (H.pointCentralizer x).carrier (Over.mk (𝟙 _)) ↔ g * x = x * g := by
  rw [mem_pointCentralizer, toUnit_comp_rational]

variable [CharZero F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  {G Q : GroupScheme (Spec (CommRingCat.of F))}

/-- The restriction of `q` to the full centralizers maps neutral components compatibly. -/
theorem map_comp_neutralι (hG : IsConnectedReductive G) (hQ : IsConnectedReductive Q)
    (x : rationalPoints G) (q : G ⟶ Q) :
    IdentityComponent.map (fullCentralizerMap hG hQ x q) ≫ neutralι hQ (rationalPoints.map q x) =
      neutralι hG x ≫ q := by
  simp only [neutralι, map_identityComponentι_assoc, fullCentralizerMap_comp, Category.assoc]

/-- The neutral centralizer in the source lies in the inverse image of the neutral
centralizer of the image. -/
theorem range_neutralι_le_descendantι (hG : IsConnectedReductive G)
    (hQ : IsConnectedReductive Q) (x : rationalPoints G) (q : G ⟶ Q) :
    SubgroupFunctor.range (neutralι hG x) ≤
      SubgroupFunctor.range (descendantι hQ (rationalPoints.map q x) q) := by
  rw [range_descendantι]
  intro T t ht
  obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
  refine ⟨b ≫ (IdentityComponent.map (fullCentralizerMap hG hQ x q)).hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, map_comp_neutralι, Grp.comp_hom_hom, Category.assoc]

variable {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- The inverse image of the neutral centralizer of the image is connected. -/
theorem connectedSpace_descendant (h : CentralQuotient i q) (x : rationalPoints G) :
    ConnectedSpace (descendant h.target (rationalPoints.map q x) q).X.left := by
  have hT : IsTorus Z.toGrp := h.induced.isTorus
  have : Smooth Z.toGrp.X.hom := IsTorus.smooth hT
  have : GeometricallyConnected Z.toGrp.X.hom := hT.isRelativeTorus.geometricallyConnected
  have : Mono i.hom.hom := h.closed.mono_overHom
  have := h.source.isAffineHom
  have := h.target.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : Smooth q.hom.hom.left :=
    h.quotient.smooth_of_smooth_kernel ⟨inferInstance, rfl⟩ inferInstance
  have : Surjective q.hom.hom.left := h.quotient.2.1
  have : GeometricallyConnected (GroupScheme.kernel q).X.hom :=
    KernelRepresentative.geometricallyConnected q i h.quotient.2.2.2
  exact SubgroupPreimage.connectedSpace_of_geometricallyConnected_kernel q _

/-- The inverse image of the neutral centralizer of the image lies in the neutral
centralizer: on the connected inverse image the commutator with `x` is a torsion point
of the central torus that is trivial at the unit, hence trivial. -/
theorem range_descendantι_le_neutralι (h : CentralQuotient i q) (x : rationalPoints G) :
    SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q) ≤
      SubgroupFunctor.range (neutralι h.source x) := by
  have hE := connectedSpace_descendant h x
  have := h.source.isAffineHom
  have := h.source.smooth
  have : Mono i.hom.hom := h.closed.mono_overHom
  have : IsClosedImmersion i.hom.hom.left := h.closed
  have : IsSeparated Z.toGrp.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have hT : IsTorus Z.toGrp := h.induced.isTorus
  have : Smooth Z.toGrp.X.hom := IsTorus.smooth hT
  let e := (descendantι h.target (rationalPoints.map q x) q).hom.hom
  let xT := toUnit (descendant h.target (rationalPoints.map q x) q).X ≫ x
  -- The image of `e` in `Q` centralizes the image of `x`.
  have hcomm_q : (e ≫ q.hom.hom) * (xT ≫ q.hom.hom) = (xT ≫ q.hom.hom) * (e ≫ q.hom.hom) := by
    have hw : e ≫ q.hom.hom =
        (SubgroupPreimage.projection q (neutralι h.target (rationalPoints.map q x))).hom.hom ≫
          (neutralι h.target (rationalPoints.map q x)).hom.hom :=
      (SubgroupPreimage.isPullback q (neutralι h.target (rationalPoints.map q x))).w
    have hmem : e ≫ q.hom.hom ∈
        (Q.pointCentralizer (rationalPoints.map q x)).carrier
          (descendant h.target (rationalPoints.map q x) q).X := by
      rw [hw]
      apply (fullCentralizer h.target (rationalPoints.map q x)).represents.2.le
      exact SubgroupFunctor.mem_range.mpr
        ⟨(SubgroupPreimage.projection q (neutralι h.target (rationalPoints.map q x))).hom.hom ≫
          (identityComponentι _).hom.hom, by rw [Category.assoc]; rfl⟩
    rw [mem_pointCentralizer] at hmem
    have hx : toUnit (descendant h.target (rationalPoints.map q x) q).X ≫
        rationalPoints.map q x = xT ≫ q.hom.hom := by
      simp only [xT, Category.assoc, rationalPoints.map_apply]
    rwa [hx] at hmem
  -- The commutator of `e` with `x`.
  let κ := e⁻¹ * xT * e * xT⁻¹
  have hκq : κ ≫ q.hom.hom = 1 := by
    simp only [κ, MonObj.mul_comp, GrpObj.inv_comp]
    rw [mul_inv_eq_one, mul_assoc, ← hcomm_q, inv_mul_cancel_left]
  obtain ⟨w, hw⟩ : ∃ w, w ≫ i.hom.hom = κ := by
    have hk : κ ∈ (SubgroupFunctor.range (kernelι q)).carrier _ := by
      rw [mem_range_kernelι_iff]
      exact hκq
    rw [h.quotient.2.2.2] at hk
    exact SubgroupFunctor.mem_range.mp hk
  obtain ⟨N, hN, hpow⟩ := h.source.exists_pow_eq_one_of_mem_center_derived
  have hcen : κ ∈ (center G).carrier _ := hw ▸ h.central _ w
  have hder : κ ∈ (derivedSubgroup G).carrier _ := by
    have := derivedSubgroup_containsCommutators G _ e⁻¹ xT
    rwa [inv_inv] at this
  have hwN : w ^ N = 1 := by
    apply (cancel_mono i.hom.hom).mp
    rw [MonObj.pow_comp, hw, hpow _ κ hcen hder, MonObj.one_comp]
  have h1κ : (1 : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ _) ≫ κ = 1 := by
    simp only [κ, MonObj.comp_mul, GrpObj.comp_inv, MonObj.one_comp]
    group
  have hw1 : (1 : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ _) ≫ w = 1 := by
    apply (cancel_mono i.hom.hom).mp
    rw [Category.assoc, hw, h1κ, MonObj.one_comp]
  have hNu : IsUnit (N : Γ(Spec (CommRingCat.of F), ⊤)) := by
    have hNF : IsUnit (N : F) := (Nat.cast_ne_zero.mpr hN.ne').isUnit
    simpa using hNF.map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  have hw' : w = 1 :=
    Langlands.GroupScheme.eq_one_of_pow_eq_one_of_connected_test Z.toGrp hNu w hwN 1 hw1
  have hκ1 : κ = 1 := by rw [← hw, hw', MonObj.one_comp]
  have hcx : e ∈ (G.pointCentralizer x).carrier _ := by
    rw [mem_pointCentralizer]
    exact (comm_eq_one_iff e xT).mp hκ1
  have hle : SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q) ≤
      G.pointCentralizer x := by
    intro T t ht
    obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp ht
    exact (G.pointCentralizer x).comp_mem b hcx
  let ψ := (fullCentralizer h.source x).represents.factorHom
    (descendantι h.target (rationalPoints.map q x) q) hle
  have hfac : IdentityComponent.factor (fullCentralizer h.source x).group ψ ≫
      neutralι h.source x = descendantι h.target (rationalPoints.map q x) q := by
    rw [neutralι, ← Category.assoc, factor_identityComponentι,
      SubgroupFunctor.IsRepresentedBy.factorHom_comp]
  intro T t ht
  obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  refine SubgroupFunctor.mem_range.mpr
    ⟨b ≫ (IdentityComponent.factor (fullCentralizer h.source x).group ψ).hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, hfac]

omit [CharZero F] in
/-- Rational points of the central torus inject. -/
theorem map_injective (h : CentralQuotient i q) : Function.Injective (rationalPoints.map i) := by
  intro a b hab
  have := h.closed.mono_overHom
  exact (cancel_mono i.hom.hom).mp hab

omit [CharZero F] in
/-- The commutator with `x` depends only on the image in `Q`. -/
theorem comm_eq_of_map_eq (h : CentralQuotient i q) (x g g' : rationalPoints G)
    (he : rationalPoints.map q g = rationalPoints.map q g') :
    g⁻¹ * x * g * x⁻¹ = g'⁻¹ * x * g' * x⁻¹ := by
  obtain ⟨t, ht, -⟩ := h.same_section g g' he
  subst ht
  have hc : Commute (rationalPoints.map i t) x := commute_of_mem_center (h.central _ t) x
  have hx : (rationalPoints.map i t)⁻¹ * x * rationalPoints.map i t = x := by
    rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
  rw [show (rationalPoints.map i t * g')⁻¹ * x * (rationalPoints.map i t * g') * x⁻¹ =
      g'⁻¹ * ((rationalPoints.map i t)⁻¹ * x * rationalPoints.map i t) * g' * x⁻¹ by group, hx]

omit [CharZero F] in
/-- A rational point of a group commuting with `x` exactly when it lies in the range of the
full centralizer. -/
theorem mem_range_fullCentralizer_iff {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (x g : rationalPoints H) :
    g ∈ (SubgroupFunctor.range (fullCentralizer hH x).hom).carrier (Over.mk (𝟙 _)) ↔
      g * x = x * g := by
  rw [(fullCentralizer hH x).represents.2, mem_pointCentralizer_rational]

theorem mem_range_descendantι_iff (h : CentralQuotient i q) (x g : rationalPoints G) :
    g ∈ (SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q)).carrier
        (Over.mk (𝟙 _)) ↔
      rationalPoints.map q g ∈
        (SubgroupFunctor.range (neutralι h.target (rationalPoints.map q x))).carrier
          (Over.mk (𝟙 _)) := by
  rw [range_descendantι, SubgroupFunctor.mem_comap]
  rfl

/-- A rational point of the inverse image of the neutral centralizer commutes with `x`. -/
theorem commute_of_mem_range_descendantι (h : CentralQuotient i q) (x g : rationalPoints G)
    (hg : g ∈ (SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q)).carrier
      (Over.mk (𝟙 _))) :
    g * x = x * g := by
  obtain ⟨g₀, rfl⟩ := SubgroupFunctor.mem_range.mp (range_descendantι_le_neutralι h x _ hg)
  rw [← mem_range_fullCentralizer_iff h.source]
  exact SubgroupFunctor.mem_range.mpr
    ⟨g₀ ≫ (identityComponentι _).hom.hom, by rw [neutralι, Grp.comp_hom_hom, Category.assoc]⟩

omit [CharZero F] in
/-- Every rational point of the full centralizer of the image has a central commutator
class, the same for all its lifts. -/
theorem exists_comm (h : CentralQuotient i q) (x : rationalPoints G)
    (c : rationalPoints (fullCentralizer h.target (rationalPoints.map q x)).group) :
    ∃ z : rationalPoints Z.toGrp, ∀ g : rationalPoints G,
      rationalPoints.map q g =
          rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c →
        rationalPoints.map i z = g⁻¹ * x * g * x⁻¹ := by
  obtain ⟨g₀, hg₀⟩ :=
    h.surjective (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c)
  have hmem : g₀⁻¹ * x * g₀ * x⁻¹ ∈ (rationalPoints.map i).range := by
    rw [← h.kernel, MonoidHom.mem_ker]
    have hc := (mem_range_fullCentralizer_iff h.target (rationalPoints.map q x)
      (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c)).mp
      (SubgroupFunctor.mem_range.mpr ⟨c, rfl⟩)
    simp only [map_mul, map_inv, hg₀]
    rw [comm_eq_one_iff]
    exact hc
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, fun g hg => hz.trans (comm_eq_of_map_eq h x g₀ g (hg₀.trans hg.symm))⟩

/-- The commutator class homomorphism on rational points of the full centralizer. -/
def delta0 (h : CentralQuotient i q) (x : rationalPoints G) :
    rationalPoints (fullCentralizer h.target (rationalPoints.map q x)).group →*
      rationalPoints Z.toGrp :=
  MonoidHom.mk' (fun c => (exists_comm h x c).choose) (by
    intro c c'
    obtain ⟨g, hg⟩ :=
      h.surjective (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c)
    obtain ⟨g', hg'⟩ :=
      h.surjective (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c')
    have hs := (exists_comm h x c).choose_spec g hg
    have hs' := (exists_comm h x c').choose_spec g' hg'
    have hss := (exists_comm h x (c * c')).choose_spec (g * g')
      (by rw [map_mul, map_mul, hg, hg'])
    have hK : Commute (rationalPoints.map i (exists_comm h x c).choose) g'⁻¹ :=
      commute_of_mem_center (h.central _ (exists_comm h x c).choose) _
    rw [hs] at hK
    apply map_injective h
    rw [hss, map_mul, hs, hs']
    calc (g * g')⁻¹ * x * (g * g') * x⁻¹ = g'⁻¹ * (g⁻¹ * x * g * x⁻¹) * x * g' * x⁻¹ := by
          group
      _ = (g⁻¹ * x * g * x⁻¹) * g'⁻¹ * x * g' * x⁻¹ := by rw [← hK.eq]
      _ = (g⁻¹ * x * g * x⁻¹) * (g'⁻¹ * x * g' * x⁻¹) := by group)

omit [CharZero F] in
theorem delta0_spec (h : CentralQuotient i q) (x : rationalPoints G)
    (c : rationalPoints (fullCentralizer h.target (rationalPoints.map q x)).group)
    (g : rationalPoints G)
    (hg : rationalPoints.map q g =
      rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c) :
    rationalPoints.map i (delta0 h x c) = g⁻¹ * x * g * x⁻¹ :=
  (exists_comm h x c).choose_spec g hg

/-- The commutator class vanishes on the rational points of the neutral centralizer. -/
theorem delta0_eq_one_of_mem (h : CentralQuotient i q) (x : rationalPoints G)
    (c : rationalPoints (fullCentralizer h.target (rationalPoints.map q x)).group)
    (hc : c ∈ rationalIdentitySubgroup (fullCentralizer h.target (rationalPoints.map q x)).group) :
    delta0 h x c = 1 := by
  obtain ⟨c₀, rfl⟩ := (mem_rationalIdentitySubgroup _ c).mp hc
  obtain ⟨g, hg⟩ := h.surjective
    (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom
      (c₀ ≫ (identityComponentι _).hom.hom))
  have hmem : g ∈ (SubgroupFunctor.range
      (descendantι h.target (rationalPoints.map q x) q)).carrier (Over.mk (𝟙 _)) := by
    rw [mem_range_descendantι_iff h, hg]
    exact SubgroupFunctor.mem_range.mpr
      ⟨c₀, by rw [neutralι, Grp.comp_hom_hom, ← Category.assoc]; rfl⟩
  apply map_injective h
  rw [delta0_spec h x _ g hg, map_one, comm_eq_one_iff]
  exact commute_of_mem_range_descendantι h x g hmem

/-- The explicit form of the component-index statement. -/
theorem rationalComponentRatio_explicit (h : CentralQuotient i q) (x : rationalPoints G) :
    SubgroupFunctor.range (neutralι h.source x) =
        SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q) ∧
      Function.Injective (rationalComponentMap (fullCentralizerMap h.source h.target x q)) ∧
      (∃ δ : RationalComponents h.target (rationalPoints.map q x) →* rationalPoints Z.toGrp,
        δ.ker = (rationalComponentMap (fullCentralizerMap h.source h.target x q)).range ∧
        δ.range = classStabilizer h.central x ∧
        ∀ (c : rationalPoints (fullCentralizer h.target (rationalPoints.map q x)).group)
          (g : rationalPoints G),
          rationalPoints.map q g =
              rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c →
            rationalPoints.map i (δ (rationalComponentProjection
              (fullCentralizer h.target (rationalPoints.map q x)).group c)) =
                g⁻¹ * x * g * x⁻¹) ∧
      Finite (classStabilizer h.central x) ∧
      Nat.card (RationalComponents h.target (rationalPoints.map q x)) =
        Nat.card (RationalComponents h.source x) * Nat.card (classStabilizer h.central x) := by
  -- Injectivity of the map of component groups.
  have hf_inj : Function.Injective
      (rationalComponentMap (fullCentralizerMap h.source h.target x q)) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨c₁, rfl⟩ := rationalComponentProjection_surjective _ a
    rw [rationalComponentMap_projection, ← MonoidHom.mem_ker,
      ker_rationalComponentProjection] at ha
    obtain ⟨d₀, hd₀⟩ := (mem_rationalIdentitySubgroup _ _).mp ha
    have hg : c₁ ≫ (fullCentralizer h.source x).hom.hom.hom ∈ (SubgroupFunctor.range
        (descendantι h.target (rationalPoints.map q x) q)).carrier (Over.mk (𝟙 _)) := by
      rw [mem_range_descendantι_iff h]
      refine SubgroupFunctor.mem_range.mpr ⟨d₀, ?_⟩
      rw [neutralι, Grp.comp_hom_hom, ← Category.assoc, hd₀,
        rationalPoints.map_apply q (c₁ ≫ (fullCentralizer h.source x).hom.hom.hom),
        Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
        fullCentralizerMap_comp]
    obtain ⟨g₀, hg₀⟩ :=
      SubgroupFunctor.mem_range.mp (range_descendantι_le_neutralι h x _ hg)
    have hc₁ : g₀ ≫ (identityComponentι _).hom.hom = c₁ := by
      have := (fullCentralizer h.source x).represents.1
      apply (cancel_mono (fullCentralizer h.source x).hom.hom.hom).mp
      rw [Category.assoc, ← Grp.comp_hom_hom]
      exact hg₀
    rw [← MonoidHom.mem_ker, ker_rationalComponentProjection]
    exact (mem_rationalIdentitySubgroup _ _).mpr ⟨g₀, hc₁⟩
  -- The connecting homomorphism.
  let δ := rationalComponentLift (fullCentralizer h.target (rationalPoints.map q x)).group
    (delta0 h x) (fun c hc => delta0_eq_one_of_mem h x c hc)
  have hspec : ∀ (c : rationalPoints (fullCentralizer h.target (rationalPoints.map q x)).group)
      (g : rationalPoints G),
      rationalPoints.map q g =
          rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c →
        rationalPoints.map i (δ (rationalComponentProjection
          (fullCentralizer h.target (rationalPoints.map q x)).group c)) =
            g⁻¹ * x * g * x⁻¹ :=
    fun c g hg => delta0_spec h x c g hg
  have hker : δ.ker = (rationalComponentMap (fullCentralizerMap h.source h.target x q)).range := by
    ext b
    obtain ⟨c, rfl⟩ := rationalComponentProjection_surjective _ b
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro h1
      obtain ⟨g, hg⟩ :=
        h.surjective (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c)
      have hs := hspec c g hg
      rw [h1, map_one, eq_comm, comm_eq_one_iff, ← mem_range_fullCentralizer_iff h.source] at hs
      obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hs
      refine ⟨rationalComponentProjection _ a, ?_⟩
      rw [rationalComponentMap_projection]
      congr 1
      have := (fullCentralizer h.target (rationalPoints.map q x)).represents.1
      apply (cancel_mono (fullCentralizer h.target (rationalPoints.map q x)).hom.hom.hom).mp
      rw [Category.assoc, ← Grp.comp_hom_hom, fullCentralizerMap_comp, Grp.comp_hom_hom,
        ← Category.assoc, ha]
      exact hg
    · rintro ⟨a, ha⟩
      obtain ⟨a', rfl⟩ := rationalComponentProjection_surjective _ a
      rw [rationalComponentMap_projection] at ha
      rw [← ha]
      apply map_injective h
      rw [hspec _ (a' ≫ (fullCentralizer h.source x).hom.hom.hom), map_one, comm_eq_one_iff,
        ← mem_range_fullCentralizer_iff h.source]
      · exact SubgroupFunctor.mem_range.mpr ⟨a', rfl⟩
      · change (a' ≫ (fullCentralizer h.source x).hom.hom.hom) ≫ q.hom.hom =
          (a' ≫ (fullCentralizerMap h.source h.target x q).hom.hom) ≫
            (fullCentralizer h.target (rationalPoints.map q x)).hom.hom.hom
        rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
          fullCentralizerMap_comp]
  have hrange : δ.range = classStabilizer h.central x := by
    ext z
    rw [MonoidHom.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨c, rfl⟩ := rationalComponentProjection_surjective _ b
      obtain ⟨g, hg⟩ :=
        h.surjective (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c)
      have hs := hspec c g hg
      exact ⟨g, by rw [hs, inv_mul_cancel_right]⟩
    · rintro ⟨g, hg⟩
      have hqz : rationalPoints.map q (rationalPoints.map i z) = 1 := by
        rw [← MonoidHom.mem_ker, h.kernel]
        exact ⟨z, rfl⟩
      have hqg : rationalPoints.map q g * rationalPoints.map q x =
          rationalPoints.map q x * rationalPoints.map q g := by
        have := congrArg (rationalPoints.map q) hg
        rw [map_mul, map_mul, map_inv, map_mul, hqz, one_mul, mul_assoc,
          inv_mul_eq_iff_eq_mul] at this
        exact this.symm
      rw [← mem_range_fullCentralizer_iff h.target] at hqg
      obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp hqg
      refine ⟨rationalComponentProjection _ c, ?_⟩
      apply map_injective h
      rw [hspec c g hc.symm]
      exact mul_inv_eq_iff_eq_mul.mpr hg
  have hfin : Finite (classStabilizer h.central x) := by
    rw [← hrange]
    exact Finite.of_surjective δ.rangeRestrict δ.rangeRestrict_surjective
  refine ⟨le_antisymm (range_neutralι_le_descendantι h.source h.target x q)
    (range_descendantι_le_neutralι h x), hf_inj, ⟨δ, hker, hrange, hspec⟩, hfin, ?_⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup δ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange δ).toEquiv,
    Nat.card_congr (MulEquiv.subgroupCongr hker).toEquiv,
    Nat.card_congr (MulEquiv.subgroupCongr hrange).toEquiv,
    ← Nat.card_congr (MonoidHom.ofInjective hf_inj).toEquiv, mul_comm]

end RationalComponentRatio

/-- The component index across a central induced-torus quotient. -/
theorem rationalComponentRatio : RationalComponentRatioStatement.{u} := by
  intro F _ _ Z G Q i q h x
  exact RationalComponentRatio.rationalComponentRatio_explicit h x

end Langlands.Stabilization.Geometric.Descent
