import Langlands.Stabilization.Geometric.Descent.StableComponentRatio
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Stable component ratio: geometric commutators and rational descent

`stableComponentRatio` proves `StableComponentRatioStatement`. A rational point `d` of the
component scheme of the centralizer of `y = q x` is sent to the rational central element `z` with
`i z = g⁻¹ x g x⁻¹` for every geometric lift `g` of `d`; Galois descent makes `z` rational. Of
`RationalComponentRatioStatement` only the neutral-preimage assertion is used. -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison

namespace StableComponentRatio

variable {F : Type u} [Field F]

/-- The geometric test scheme `Spec F̄` over `Spec F`. -/
abbrev Ω (F : Type u) [Field F] : Over (Spec (CommRingCat.of F)) :=
  (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (AlgebraicClosure F)))

/-- Geometric points in the coefficient convention. -/
abbrev Geo (H : GroupScheme (Spec (CommRingCat.of F))) :=
  H.affinePoints (CommAlgCat.of F (AlgebraicClosure F))

variable {H K : GroupScheme (Spec (CommRingCat.of F))}

/-- A homomorphism acting on geometric points. -/
abbrev gmap (f : H ⟶ K) : Geo H →* Geo K := H.affinePointsTarget f _

/-- The geometric point attached to a rational point. -/
def bar (x : rationalPoints H) : Geo H :=
  GaloisPoint.extend F (AlgebraicClosure F) H (rationalCoeffEquiv F H x)

/-- Galois conjugation on geometric points. -/
abbrev conj (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Geo H →* Geo H :=
  GaloisPoint.conjugate F (AlgebraicClosure F) H σ

theorem toUnit_comp (x : rationalPoints H) : toUnit (Ω F) ≫ x = bar x := by
  apply Over.OverMorphism.ext
  change _ = baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F H x).left
  rw [rationalCoeffEquiv_left]
  rfl

theorem bar_map (f : H ⟶ K) (x : rationalPoints H) :
    bar (rationalPoints.map f x) = gmap f (bar x) := by
  rw [bar, bar, rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (H.affinePointsTarget_naturality f _) _

theorem bar_mul (x y : rationalPoints H) : bar (x * y) = bar x * bar y := by
  simp only [bar, map_mul]

theorem bar_inv (x : rationalPoints H) : bar x⁻¹ = (bar x)⁻¹ := by
  simp only [bar, map_inv]

theorem bar_injective [IsAffineHom H.X.hom] : Function.Injective (bar (H := H)) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  intro x y h
  exact (rationalCoeffEquiv F H).injective (GaloisPoint.extend_injective F _ H h)

theorem conj_bar (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : rationalPoints H) :
    conj σ (bar x) = bar x :=
  GaloisPoint.conjugate_extend _ _ _ σ _

theorem conj_map (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (f : H ⟶ K) (g : Geo H) :
    conj σ (gmap f g) = gmap f (conj σ g) :=
  DFunLike.congr_fun (H.affinePointsTarget_naturality f (CommAlgCat.ofHom σ.toAlgHom)) g

theorem conj_mem_range (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (f : H ⟶ K)
    {g : Geo K} (hg : g ∈ (SubgroupFunctor.range f).carrier (Ω F)) :
    conj σ g ∈ (SubgroupFunctor.range f).carrier (Ω F) := by
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  exact SubgroupFunctor.mem_range.mpr ⟨conj σ s, (conj_map σ f s).symm⟩

theorem descend [CharZero F] [IsAffineHom H.X.hom] {g : Geo H}
    (hg : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, conj σ g = g) :
    ∃ r : rationalPoints H, bar r = g := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) H g).mpr hg
  obtain ⟨r, rfl⟩ := (rationalCoeffEquiv F H).surjective z
  exact ⟨r, hz⟩

/-- Translation from the base-changed group. -/
abbrev eps (H : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints (baseChanged F (AlgebraicClosure F) H) ≃* Geo H :=
  baseChangeCoeffEquiv F (AlgebraicClosure F) H

theorem eps_map (f : H ⟶ K) (c : rationalPoints (baseChanged F (AlgebraicClosure F) H)) :
    eps K (rationalPoints.map ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map f) c) =
      gmap f (eps H c) :=
  baseChangeCoeffEquiv_map F _ f c

theorem eps_extend (x : rationalPoints H) :
    eps H (rationalExtend F (AlgebraicClosure F) H x) = bar x :=
  baseChangeCoeffEquiv_rationalExtend F _ H x

theorem gmap_injective_of_closed (f : H ⟶ K) (hf : IsClosedSubgroup f) :
    Function.Injective (gmap f) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono f.hom.hom).mp h

/-- The commutator of a geometric point with a fixed rational point. -/
def comm (x : rationalPoints H) (g : Geo H) : Geo H := g⁻¹ * bar x * g * (bar x)⁻¹

theorem comm_eq_one_iff (x : rationalPoints H) (g : Geo H) :
    comm x g = 1 ↔ g * bar x = bar x * g := by
  rw [comm, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact eq_comm

theorem comm_mul (x : rationalPoints H) {g₁ : Geo H} (hc : ∀ a : Geo H, Commute (comm x g₁) a)
    (g₂ : Geo H) : comm x (g₁ * g₂) = comm x g₁ * comm x g₂ := by
  have e : comm x (g₁ * g₂) = g₂⁻¹ * comm x g₁ * (bar x * g₂ * (bar x)⁻¹) := by
    simp only [comm]; group
  rw [e, ← (hc g₂⁻¹).eq]
  simp only [comm]; group

theorem conj_comm (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : rationalPoints H)
    (g : Geo H) : conj σ (comm x g) = comm x (conj σ g) := by
  simp only [comm, map_mul, map_inv, conj_bar]

theorem comm_bar (x g : rationalPoints H) : comm x (bar g) = bar (g⁻¹ * x * g * x⁻¹) := by
  simp only [comm, bar_mul, bar_inv]

theorem bar_one : bar (1 : rationalPoints H) = 1 := by
  simp only [bar, map_one]

theorem gmap_comm (f : H ⟶ K) (x : rationalPoints H) (g : Geo H) :
    gmap f (comm x g) = comm (rationalPoints.map f x) (gmap f g) := by
  simp only [comm, map_mul, map_inv, bar_map]

theorem map_injective_of_closed (f : H ⟶ K) (hf : IsClosedSubgroup f) :
    Function.Injective (rationalPoints.map f) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono f.hom.hom).mp h

theorem isConj_eps_iff {a b : rationalPoints (baseChanged F (AlgebraicClosure F) H)} :
    IsConj (eps H a) (eps H b) ↔ IsConj a b :=
  ⟨fun hab => by simpa using (eps H).symm.toMonoidHom.map_isConj hab,
    fun hab => (eps H).toMonoidHom.map_isConj hab⟩

section Geometric

variable {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  {G Q : GroupScheme (Spec (CommRingCat.of F))}
  {i : Z.toGrp ⟶ G} {q : G ⟶ Q} (h : CentralQuotient i q) (x : rationalPoints G)

include h in
theorem kernel_geo (g : Geo G) : gmap q g = 1 ↔ g ∈ (gmap i).range := by
  change g ≫ q.hom.hom = 1 ↔ _
  rw [← mem_range_kernelι_iff, h.quotient.2.2.2, SubgroupFunctor.mem_range]
  rfl

include h in
theorem central_geo (z : Geo Z.toGrp) (g : Geo G) : Commute (gmap i z) g :=
  commute_of_mem_center (h.central (Ω F) z) g

include h in
theorem surjective_geo : Function.Surjective (gmap q) :=
  inducedTorusQuotientPointSurjectivity F (AlgebraicClosure F) Z G Q i q h.induced h.closed
    h.central h.source h.target h.quotient

theorem mem_full_geo {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H)
    (y : rationalPoints H) (c : Geo H) :
    c ∈ (SubgroupFunctor.range (fullCentralizer hH y).hom).carrier (Ω F) ↔
      c * bar y = bar y * c := by
  rw [(fullCentralizer hH y).represents.2, mem_pointCentralizer, toUnit_comp]

theorem mem_full_rat {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H)
    (y c : rationalPoints H) :
    c ∈ (SubgroupFunctor.range (fullCentralizer hH y).hom).carrier (𝟙_ _) ↔ c * y = y * c := by
  have hu : toUnit (𝟙_ (Over (Spec (CommRingCat.of F)))) = 𝟙 _ := toUnit_unique _ _
  rw [(fullCentralizer hH y).represents.2, mem_pointCentralizer, hu, Category.id_comp]

include h in
theorem map_q_map_i (z : rationalPoints Z.toGrp) :
    rationalPoints.map q (rationalPoints.map i z) = 1 := by
  rw [← MonoidHom.mem_ker, h.kernel]
  exact ⟨z, rfl⟩

include h in
theorem kernel_rat (w : rationalPoints G) (hw : rationalPoints.map q w = 1) :
    ∃ z, rationalPoints.map i z = w := by
  have hw' : w ∈ (rationalPoints.map q).ker := hw
  rw [h.kernel] at hw'
  exact hw'

include h in
theorem bar_map_injective :
    Function.Injective fun z : rationalPoints Z.toGrp => bar (rationalPoints.map i z) := by
  have := h.source.isAffineHom
  exact bar_injective.comp (map_injective_of_closed i h.closed)

theorem proj_ker_geo {H : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom]
    [IsAffineHom H.X.hom] (m : Components.Model H) (c : Geo H) :
    gmap m.proj c = 1 ↔ c ∈ (SubgroupFunctor.range (identityComponentι H)).carrier (Ω F) := by
  change c ≫ m.proj.hom.hom = 1 ↔ _
  rw [← mem_range_kernelι_iff, m.quotient.2.2.2]

theorem proj_surjective_geo {H : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom]
    [IsAffineHom H.X.hom] (m : Components.Model H) : Function.Surjective (gmap m.proj) := by
  intro p
  obtain ⟨p', rfl⟩ := (eps m.group).surjective p
  obtain ⟨c', hc'⟩ := (m.extend (AlgebraicClosure F)).comparison_surjective p'
  obtain ⟨c, rfl⟩ := rationalComponentProjection_surjective _ c'
  refine ⟨eps H c, ?_⟩
  rw [← hc', Components.Model.comparison_projection]
  exact (eps_map m.proj c).symm

variable [CharZero F]

local notation "C" => fullCentralizer h.source x
local notation "D" => fullCentralizer h.target (rationalPoints.map q x)
set_option quotPrecheck false in
local notation "P" => (Components.model (fullCentralizer h.target (rationalPoints.map q x)).group)

theorem neutral_D_iff (c : Geo (D).group) :
    gmap (D).hom c ∈ (SubgroupFunctor.range (neutralι h.target (rationalPoints.map q x))).carrier
      (Ω F) ↔ gmap (P).proj c = 1 := by
  rw [proj_ker_geo]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, gmap_injective_of_closed _ (D).closed ?_⟩
    change (u ≫ (identityComponentι (D).group).hom.hom) ≫ (D).hom.hom.hom = c ≫ (D).hom.hom.hom
    rw [Category.assoc]
    exact hu
  · intro hc
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hc
    subst hu
    refine SubgroupFunctor.mem_range.mpr ⟨u, ?_⟩
    change u ≫ (identityComponentι (D).group ≫ (D).hom).hom.hom =
      (u ≫ (identityComponentι (D).group).hom.hom) ≫ (D).hom.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]

theorem neutral_geo (hC : ConnectedSpace (C).group.X.left)
    (hN : SubgroupFunctor.range (neutralι h.source x) =
      SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q)) (g : Geo G) :
    g * bar x = bar x * g ↔
      gmap q g ∈ (SubgroupFunctor.range (neutralι h.target (rationalPoints.map q x))).carrier
        (Ω F) := by
  rw [← mem_full_geo h.source x g]
  constructor
  · intro hg
    obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hg
    subst hs
    have e : (C).hom ≫ q = factor (D).group (fullCentralizerMap h.source h.target x q) ≫
        neutralι h.target (rationalPoints.map q x) := by
      rw [neutralι, ← Category.assoc, factor_identityComponentι, fullCentralizerMap_comp]
    refine SubgroupFunctor.mem_range.mpr
      ⟨s ≫ (factor (D).group (fullCentralizerMap h.source h.target x q)).hom.hom, ?_⟩
    change _ = (s ≫ (C).hom.hom.hom) ≫ q.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, e]
  · intro hg
    have hd : g ∈ (SubgroupFunctor.range
        (descendantι h.target (rationalPoints.map q x) q)).carrier (Ω F) := by
      rw [range_descendantι]
      exact hg
    rw [← hN] at hd
    obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hd
    subst hs
    refine SubgroupFunctor.mem_range.mpr ⟨s ≫ (identityComponentι (C).group).hom.hom, ?_⟩
    change _ = s ≫ (identityComponentι (C).group ≫ (C).hom).hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]

omit [CharZero F] in
theorem comm_mem {c : Geo (D).group} {g : Geo G} (hg : gmap q g = gmap (D).hom c) :
    comm x g ∈ (gmap i).range := by
  rw [← kernel_geo h, gmap_comm, hg, comm_eq_one_iff, ← mem_full_geo h.target]
  exact SubgroupFunctor.mem_range.mpr ⟨c, rfl⟩

omit [CharZero F] in
theorem comm_commute {c : Geo (D).group} {g : Geo G} (hg : gmap q g = gmap (D).hom c)
    (a : Geo G) : Commute (comm x g) a := by
  obtain ⟨z, hz⟩ := comm_mem h x hg
  rw [← hz]
  exact central_geo h z a

/-- `c` is a geometric point of the centralizer of `y` over the component `d`, and `g` is a
geometric point of `G` above the image of `c` in `Q`. -/
def Lift (d : rationalPoints (P).group) (c : Geo (D).group) (g : Geo G) : Prop :=
  gmap (P).proj c = bar d ∧ gmap q g = gmap (D).hom c

theorem lift_exists (d : rationalPoints (P).group) : ∃ c g, Lift h x d c g := by
  obtain ⟨c, hc⟩ := proj_surjective_geo (P) (bar d)
  obtain ⟨g, hg⟩ := surjective_geo h (gmap (D).hom c)
  exact ⟨c, g, hc, hg⟩

theorem lift_conj (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {d : rationalPoints (P).group}
    {c : Geo (D).group} {g : Geo G} (hl : Lift h x d c g) :
    Lift h x d (conj σ c) (conj σ g) :=
  ⟨by rw [← conj_map, hl.1, conj_bar], by rw [← conj_map, hl.2, conj_map]⟩

set_option quotPrecheck false in
/-- The hypothesis that the full centralizer of `x` is connected. -/
local notation "HC" => ConnectedSpace (fullCentralizer h.source x).group.X.left
/-- The neutral component of the centralizer of `x` is the preimage of the neutral component of
the centralizer of its image. -/
local notation "HN" => SubgroupFunctor.range (neutralι h.source x) =
  SubgroupFunctor.range (descendantι h.target (rationalPoints.map q x) q)

theorem commute_iff (hC : HC) (hN : HN) {c : Geo (D).group} {g : Geo G}
    (hg : gmap q g = gmap (D).hom c) : g * bar x = bar x * g ↔ gmap (P).proj c = 1 := by
  rw [neutral_geo h x hC hN, hg, neutral_D_iff h x]

theorem comm_eq_iff (hC : HC) (hN : HN) {c₁ c₂ : Geo (D).group} {g₁ g₂ : Geo G}
    (h₁ : gmap q g₁ = gmap (D).hom c₁) (h₂ : gmap q g₂ = gmap (D).hom c₂) :
    comm x g₁ = comm x g₂ ↔ gmap (P).proj c₁ = gmap (P).proj c₂ := by
  have hm : gmap q (g₁⁻¹ * g₂) = gmap (D).hom (c₁⁻¹ * c₂) := by
    rw [map_mul, map_inv, map_mul, map_inv, h₁, h₂]
  have e : comm x g₂ = comm x g₁ * comm x (g₁⁻¹ * g₂) := by
    rw [← comm_mul x (comm_commute h x h₁), mul_inv_cancel_left]
  rw [e, left_eq_mul, comm_eq_one_iff, commute_iff h x hC hN hm, map_mul, map_inv,
    inv_mul_eq_one]

theorem comm_eq_of_lift (hC : HC) (hN : HN) {d : rationalPoints (P).group}
    {c₁ c₂ : Geo (D).group} {g₁ g₂ : Geo G}
    (h₁ : Lift h x d c₁ g₁) (h₂ : Lift h x d c₂ g₂) : comm x g₁ = comm x g₂ :=
  (comm_eq_iff h x hC hN h₁.2 h₂.2).mpr (h₁.1.trans h₂.1.symm)

theorem exists_label (hC : HC) (hN : HN) (d : rationalPoints (P).group) :
    ∃ z : rationalPoints Z.toGrp,
      ∀ c g, Lift h x d c g → bar (rationalPoints.map i z) = comm x g := by
  have := h.source.isAffineHom
  have := h.target.isAffineHom
  obtain ⟨c₀, g₀, l₀⟩ := lift_exists h x d
  obtain ⟨w, hw⟩ := descend (H := G) (g := comm x g₀) fun σ => by
    rw [conj_comm]
    exact comm_eq_of_lift h x hC hN (lift_conj h x σ l₀) l₀
  have hq : rationalPoints.map q w = 1 := by
    apply bar_injective
    rw [bar_map, hw, bar_one, (kernel_geo h _).mpr (comm_mem h x l₀.2)]
  obtain ⟨z, rfl⟩ := kernel_rat h w hq
  exact ⟨z, fun c g l => hw.trans (comm_eq_of_lift h x hC hN l₀ l)⟩

/-- The central element attached to a rational point of the component scheme. -/
def label (hC : HC) (hN : HN) (d : rationalPoints (P).group) : rationalPoints Z.toGrp :=
  (exists_label h x hC hN d).choose

theorem label_spec (hC : HC) (hN : HN) (d : rationalPoints (P).group)
    {c : Geo (D).group} {g : Geo G}
    (l : Lift h x d c g) : bar (rationalPoints.map i (label h x hC hN d)) = comm x g :=
  (exists_label h x hC hN d).choose_spec c g l

theorem label_eq (hC : HC) (hN : HN) {d : rationalPoints (P).group} {c : Geo (D).group} {g : Geo G}
    (l : Lift h x d c g) {z : rationalPoints Z.toGrp}
    (hz : bar (rationalPoints.map i z) = comm x g) : label h x hC hN d = z :=
  bar_map_injective h ((label_spec h x hC hN d l).trans hz.symm)

/-- The label as a homomorphism. -/
def labelHom (hC : HC) (hN : HN) : rationalPoints (P).group →* rationalPoints Z.toGrp :=
  MonoidHom.mk' (label h x hC hN) fun d₁ d₂ => by
    obtain ⟨c₁, g₁, l₁⟩ := lift_exists h x d₁
    obtain ⟨c₂, g₂, l₂⟩ := lift_exists h x d₂
    have l : Lift h x (d₁ * d₂) (c₁ * c₂) (g₁ * g₂) :=
      ⟨by rw [map_mul, l₁.1, l₂.1, bar_mul], by rw [map_mul, map_mul, l₁.2, l₂.2]⟩
    refine label_eq h x hC hN l ?_
    rw [map_mul, bar_mul, label_spec h x hC hN d₁ l₁, label_spec h x hC hN d₂ l₂,
      comm_mul x (comm_commute h x l₁.2)]

theorem labelHom_injective (hC : HC) (hN : HN) : Function.Injective (labelHom h x hC hN) := by
  have := (P).affine
  refine (injective_iff_map_eq_one _).mpr fun d hd => ?_
  obtain ⟨c, g, l⟩ := lift_exists h x d
  have h1 : comm x g = 1 := by
    rw [← label_spec h x hC hN d l]
    change bar (rationalPoints.map i (labelHom h x hC hN d)) = 1
    rw [hd, map_one, bar_one]
  rw [comm_eq_one_iff, commute_iff h x hC hN l.2, l.1] at h1
  exact bar_injective (h1.trans bar_one.symm)

omit [CharZero F] in
theorem mem_extended_iff (z : rationalPoints Z.toGrp) :
    z ∈ extendedClassStabilizer h.central x (AlgebraicClosure F) ↔
      ∃ g : Geo G, comm x g = bar (rationalPoints.map i z) := by
  rw [mem_extendedClassStabilizer, ← isConj_eps_iff, eps_extend, eps_extend, bar_mul, isConj_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, by rw [comm, inv_inv, ha, mul_inv_cancel_right]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [← hg, comm, inv_inv, inv_mul_cancel_right]⟩

theorem label_mem (hC : HC) (hN : HN) (d : rationalPoints (P).group) :
    labelHom h x hC hN d ∈ extendedClassStabilizer h.central x (AlgebraicClosure F) := by
  obtain ⟨c, g, l⟩ := lift_exists h x d
  exact (mem_extended_iff h x _).mpr ⟨g, (label_spec h x hC hN d l).symm⟩

theorem labelHom_surjective (hC : HC) (hN : HN) (z : rationalPoints Z.toGrp)
    (hz : z ∈ extendedClassStabilizer h.central x (AlgebraicClosure F)) :
    ∃ d, labelHom h x hC hN d = z := by
  have := (P).affine
  obtain ⟨g, hg⟩ := (mem_extended_iff h x z).mp hz
  have hc : gmap q g ∈ (SubgroupFunctor.range (D).hom).carrier (Ω F) := by
    rw [mem_full_geo, ← comm_eq_one_iff, ← gmap_comm, hg, ← bar_map, map_q_map_i h, bar_one]
  obtain ⟨c, hcg⟩ := SubgroupFunctor.mem_range.mp hc
  have hcg' : gmap q g = gmap (D).hom c := hcg.symm
  have hfix : ∀ σ, conj σ (gmap (P).proj c) = gmap (P).proj c := by
    intro σ
    rw [conj_map]
    refine (comm_eq_iff h x hC hN (?_ : gmap q (conj σ g) = gmap (D).hom (conj σ c)) hcg').mp ?_
    · rw [← conj_map, hcg', conj_map]
    · rw [← conj_comm, hg, conj_bar]
  obtain ⟨d, hd⟩ := descend hfix
  exact ⟨d, label_eq h x hC hN ⟨hd.symm, hcg'⟩ hg.symm⟩

/-- The isomorphism from rational components to the extended class stabilizer. -/
def labelEquiv (hC : HC) (hN : HN) : StableComponents h.target (rationalPoints.map q x) ≃*
    extendedClassStabilizer h.central x (AlgebraicClosure F) :=
  MulEquiv.ofBijective ((labelHom h x hC hN).codRestrict _ (label_mem h x hC hN))
    ⟨fun _ _ hab => labelHom_injective h x hC hN (congrArg Subtype.val hab),
      fun ⟨z, hz⟩ => by
        obtain ⟨d, hd⟩ := labelHom_surjective h x hC hN z hz
        exact ⟨d, Subtype.ext hd⟩⟩

theorem labelEquiv_formula (hC : HC) (hN : HN) (d : rationalPoints (P).group)
    (c : rationalPoints (baseChanged F (AlgebraicClosure F) (D).group))
    (g : rationalPoints (baseChanged F (AlgebraicClosure F) G))
    (h₁ : rationalPoints.map ((P).extend (AlgebraicClosure F)).proj c =
      rationalExtend F (AlgebraicClosure F) (P).group d)
    (h₂ : rationalPoints.map ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map q) g =
      rationalPoints.map
        ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map (D).hom) c) :
    rationalExtend F (AlgebraicClosure F) G
        (rationalPoints.map i (labelEquiv h x hC hN d).val) =
      g⁻¹ * rationalExtend F (AlgebraicClosure F) G x * g *
        (rationalExtend F (AlgebraicClosure F) G x)⁻¹ := by
  have l : Lift h x d (eps _ c) (eps G g) := by
    constructor
    · have e := congrArg (eps (P).group) h₁
      rw [eps_extend] at e
      exact (eps_map (P).proj c).symm.trans e
    · have e := congrArg (eps Q) h₂
      rwa [eps_map, eps_map] at e
  apply (eps G).injective
  rw [eps_extend, map_mul, map_mul, map_mul, map_inv, map_inv, eps_extend]
  exact label_spec h x hC hN d l

theorem labelEquiv_range (hC : HC) (hN : HN) (d : rationalPoints (P).group) :
    d ∈ (componentMap h.target (rationalPoints.map q x)).range ↔
      (labelEquiv h x hC hN d).val ∈ classStabilizer h.central x := by
  change d ∈ (P).comparison.range ↔ label h x hC hN d ∈ classStabilizer h.central x
  rw [Components.Model.range_comparison]
  have := h.source.isAffineHom
  have := (P).affine
  constructor
  · rintro ⟨c₀, rfl⟩
    obtain ⟨g₀, hg₀⟩ := h.surjective (rationalPoints.map (D).hom c₀)
    have l : Lift h x (rationalPoints.map (P).proj c₀) (bar c₀) (bar g₀) :=
      ⟨(bar_map _ _).symm, by rw [← bar_map, hg₀, bar_map]⟩
    have e := label_spec h x hC hN _ l
    rw [comm_bar] at e
    exact ⟨g₀, by rw [bar_injective e, inv_mul_cancel_right]⟩
  · rintro ⟨g₀, hg₀⟩
    obtain ⟨c, g, l⟩ := lift_exists h x d
    have hq : rationalPoints.map q g₀ * rationalPoints.map q x =
        rationalPoints.map q x * rationalPoints.map q g₀ := by
      have he := congrArg (rationalPoints.map q) hg₀
      rw [map_mul, map_mul, map_inv, map_mul, map_q_map_i h, one_mul, mul_assoc,
        inv_mul_eq_iff_eq_mul] at he
      exact he.symm
    obtain ⟨c₀, hc₀⟩ := SubgroupFunctor.mem_range.mp ((mem_full_rat h.target _ _).mpr hq)
    have hc₀' : gmap q (bar g₀) = gmap (D).hom (bar c₀) := by
      rw [← bar_map, ← bar_map]
      exact congrArg bar hc₀.symm
    have hcomm : comm x (bar g₀) = comm x g := by
      rw [comm_bar, hg₀, mul_inv_cancel_right, label_spec h x hC hN d l]
    refine ⟨c₀, bar_injective ?_⟩
    rw [bar_map]
    exact ((comm_eq_iff h x hC hN hc₀' l.2).mp hcomm).trans l.1

theorem stableComponentRatio_main (hC : HC) (hN : HN) :
    ∃ e : StableComponents h.target (rationalPoints.map q x) ≃*
        extendedClassStabilizer h.central x (AlgebraicClosure F),
      (∀ (d : rationalPoints (P).group)
        (c : rationalPoints (baseChanged F (AlgebraicClosure F) (D).group))
        (g : rationalPoints (baseChanged F (AlgebraicClosure F) G)),
        rationalPoints.map ((P).extend (AlgebraicClosure F)).proj c =
          rationalExtend F (AlgebraicClosure F) (P).group d →
        rationalPoints.map ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map q) g =
          rationalPoints.map
            ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map (D).hom) c →
        rationalExtend F (AlgebraicClosure F) G (rationalPoints.map i (e d).val) =
          g⁻¹ * rationalExtend F (AlgebraicClosure F) G x * g *
            (rationalExtend F (AlgebraicClosure F) G x)⁻¹) ∧
      (∀ d, d ∈ (componentMap h.target (rationalPoints.map q x)).range ↔
        (e d).val ∈ classStabilizer h.central x) ∧
      Nat.card (StableComponents h.target (rationalPoints.map q x)) =
        Nat.card (extendedClassStabilizer h.central x (AlgebraicClosure F)) :=
  ⟨labelEquiv h x hC hN, labelEquiv_formula h x hC hN, labelEquiv_range h x hC hN,
    Nat.card_congr (labelEquiv h x hC hN).toEquiv⟩

end Geometric

end StableComponentRatio

/-- The stable component comparison follows from the rational one. Only the first assertion of
`RationalComponentRatioStatement` is used: the neutral component of the centralizer of `x` is the
preimage of the neutral component of the centralizer of its image. -/
theorem stableComponentRatio_of_rational (hR : RationalComponentRatioStatement.{u}) :
    StableComponentRatioStatement.{u} := by
  intro F _ _ Z G Q i q h x hC
  exact StableComponentRatio.stableComponentRatio_main h x hC (hR F Z G Q i q h x).1

/-- With connected full centralizer upstairs, the rational points of the component scheme of the
centralizer downstairs are the central rational translations preserving the geometric class. -/
theorem stableComponentRatio : StableComponentRatioStatement.{u} :=
  stableComponentRatio_of_rational rationalComponentRatio

end Langlands.Stabilization.Geometric.Descent
