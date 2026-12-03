import Langlands.AlgebraicGeometry.ArtinSchreierInfinityAcyclicity
import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.BaseChangeSquare
import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.Forget
import WeilConjectures.ConstructibleSheaf.Pullback

/-!
# The Artin–Schreier kernel near infinity

Let `k` be a finite field, `Y₀` a scheme over `k`, `z` a function on `Y₀` and `T` a finite ring
in which `#k` is invertible. On the relative affine line `𝔸¹_{Y₀}` with coordinate `x`, the
function `x / z` is defined on the open `V = D(z)`. This file studies the extension by zero
`F = j_! ℒ_ψ(x / z)` of the Artin–Schreier sheaf along `j : V ⟶ 𝔸¹_{Y₀}`.

When `ψ(a) - 1` is a unit of `T` for some `a ∈ k`, the restriction of `F` to the open
`W₁ = D(x)` is the `ψ`-isotypic component of the direct image along the finite covering
`κ : N ⟶ W₁` of `Langlands.AlgebraicGeometry.ArtinSchreierInfinityFactorization`. Under the same
unit condition, the projection `𝔸¹_{Y₀} ⟶ Y₀` is locally acyclic relative to `F` at every
geometric point of `W₁`, assuming the retract, source open immersion, finite direct image and
universal homeomorphism transport properties of local acyclicity of
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`.

Independently, for every character `ψ`, the projection is locally acyclic relative to `F` at
every geometric point of `V`, where `F` is lisse and the projection is smooth. This uses only the
retract and source open immersion properties.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Etale

section BaseChange

variable {T : Type (u + 1)} [CommRing T]

/-- Base change of the extension by zero along a cartesian square of open immersions. -/
def lowerShriekBaseChangeIso {U' U Z' Z : Scheme.{u}} {g' : U' ⟶ U} {j' : U' ⟶ Z'}
    {j : U ⟶ Z} {g'' : Z' ⟶ Z} [IsOpenImmersion j] [IsOpenImmersion j']
    (hsq : IsPullback g' j' j g'') (F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (j')_!open[ModuleCat.{u + 1} T].obj ((g')^*[ModuleCat.{u + 1} T].obj F) ≅
      (g'')^*[ModuleCat.{u + 1} T].obj ((j)_!open[ModuleCat.{u + 1} T].obj F) :=
  haveI := Etale.isIso_openImmersionLowerShriekBaseChangeMap (ModuleCat.{u + 1} T) hsq
  asIso ((Etale.openImmersionLowerShriekBaseChangeMap (ModuleCat.{u + 1} T) hsq.toCommSq).app F)

/-- Local acyclicity is invariant under isomorphisms of sheaves, given the retract property. -/
lemma isLocallyAcyclicAtRelative_of_iso (hR : LocallyAcyclicRetractStatement.{u})
    {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) {G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (e : G ≅ G') (h : IsLocallyAcyclicAtRelative f x G') : IsLocallyAcyclicAtRelative f x G :=
  hR f x G G' e.hom e.inv e.hom_inv_id h

/-- The underlying abelian sheaf commutes with pullback. -/
def upperStarForgetSheafIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (g)^*[AddCommGrpCat.{u + 1}].obj (forgetSheaf F) ≅
      forgetSheaf ((g)^*[ModuleCat.{u + 1} T].obj F) :=
  asIso (upperStarForget₂Comparison T g F)

end BaseChange

section Kernel

variable {k : Type u} [Field k] [Fintype k] {Y₀ : Scheme.{u}} (c : Y₀ ⟶ Spec (.of k))
  (z : Γ(Y₀, ⊤))

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- The open `V = D(z)` of `𝔸¹_{Y₀}`. -/
abbrev infinityKernelOpen : (𝔸(PUnit.{u + 1}; Y₀)).Opens :=
  (𝔸(PUnit.{u + 1}; Y₀)).basicOpen (relPull z)

lemma isUnit_comp_infinityKernelOpen_ι_appTop {T' : Scheme.{u}}
    (g : T' ⟶ (infinityKernelOpen z).toScheme) :
    IsUnit ((g ≫ (infinityKernelOpen z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z) := by
  rw [← Category.assoc, ← appTop_relPull]
  exact isUnit_comp_basicOpen_ι_appTop _ g

/-- The function `x / z` on `V`, as a point of `𝔸¹_k`. -/
def infinityKernelPoint : (infinityKernelOpen z).toScheme ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector ((infinityKernelOpen z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c)
    fun _ ↦ (infinityKernelOpen z).ι.appTop (relCoord Y₀) *
      Ring.inverse ((infinityKernelOpen z).ι.appTop (relPull z))

omit [Fintype k] in
@[reassoc (attr := simp)]
lemma infinityKernelPoint_over :
    infinityKernelPoint c z ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityKernelOpen z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c :=
  AffineSpace.homOfVector_over _ _

omit [Fintype k] in
/-- At a point `g` of `V`: `(x / z) z = x`. -/
lemma comp_infinityKernelPoint_appTop_mul {T' : Scheme.{u}}
    (g : T' ⟶ (infinityKernelOpen z).toScheme) :
    (g ≫ infinityKernelPoint c z).appTop (lineCoord k) *
        (g ≫ (infinityKernelOpen z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z =
      (g ≫ (infinityKernelOpen z).ι).appTop (relCoord Y₀) := by
  have hz := isUnit_comp_infinityKernelOpen_ι_appTop z (𝟙 (infinityKernelOpen z).toScheme)
  rw [Category.id_comp, ← appTop_relPull] at hz
  have h : (infinityKernelOpen z).ι.appTop (relCoord Y₀) *
      Ring.inverse ((infinityKernelOpen z).ι.appTop (relPull z)) *
        (infinityKernelOpen z).ι.appTop (relPull z) =
      (infinityKernelOpen z).ι.appTop (relCoord Y₀) := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ hz, mul_one]
  have h' := congrArg (fun s ↦ g.appTop s) h
  simp only [map_mul] at h'
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityKernelPoint,
    AffineSpace.homOfVector_appTop_coord, relPull, map_mul] using h'

variable {T : Type (u + 1)} [CommRing T] [Finite T] [Invertible (Fintype.card k : T)]

/-- The Artin–Schreier sheaf `ℒ_ψ(x / z)` on `V`. -/
abbrev infinityKernelLisse (ψ : AddChar k T) :
    Sheaf (infinityKernelOpen z).toScheme.smallEtaleTopology (ModuleCat.{u + 1} T) :=
  (infinityKernelPoint c z)^*[ModuleCat.{u + 1} T].obj (artinSchreierSheaf ψ)

/-- The sheaf `F = j_! ℒ_ψ(x / z)` on `𝔸¹_{Y₀}`. -/
abbrev infinityKernelSheaf (ψ : AddChar k T) :
    Sheaf (𝔸(PUnit.{u + 1}; Y₀)).smallEtaleTopology (ModuleCat.{u + 1} T) :=
  ((infinityKernelOpen z).ι)_!open[ModuleCat.{u + 1} T].obj (infinityKernelLisse c z ψ)

/-- The open `V₁ = W₁ ∩ V` of `W₁`. -/
abbrev infinityKernelOverlap : (infinityFactorSource Y₀).toScheme.Opens :=
  (infinityFactorSource Y₀).ι ⁻¹ᵁ infinityKernelOpen z

lemma infinityKernelOverlap_ι_comp :
    (infinityKernelOverlap z).ι ≫ (infinityFactorSource Y₀).ι =
      ((infinityFactorSource Y₀).ι ∣_ infinityKernelOpen z) ≫ (infinityKernelOpen z).ι :=
  (isPullback_morphismRestrict _ _).w.symm

omit [Fintype k] in
lemma isUnit_infinityKernelOverlap_zeta :
    IsUnit (((infinityKernelOverlap z).ι ≫ infinityFactorZeta c z).appTop (lineCoord k)) := by
  have h := comp_infinityFactorZeta_appTop_mul c z (infinityKernelOverlap z).ι
  have hz := isUnit_comp_infinityKernelOpen_ι_appTop z
    ((infinityFactorSource Y₀).ι ∣_ infinityKernelOpen z)
  rw [← reassoc_of% (infinityKernelOverlap_ι_comp z), ← h] at hz
  exact isUnit_of_mul_isUnit_left hz

/-- The restriction `ζ' : V₁ ⟶ D(r)` of `ζ`. -/
def infinityKernelOverlapZeta :
    (infinityKernelOverlap z).toScheme ⟶ (infinityCoverBase k).toScheme :=
  basicOpenLift ((infinityKernelOverlap z).ι ≫ infinityFactorZeta c z) (lineCoord k)
    (isUnit_infinityKernelOverlap_zeta c z)

omit [Fintype k] in
@[reassoc]
lemma infinityKernelOverlapZeta_ι :
    infinityKernelOverlapZeta c z ≫ (infinityCoverBase k).ι =
      (infinityKernelOverlap z).ι ≫ infinityFactorZeta c z :=
  basicOpenLift_ι _ _ _

omit [Fintype k] in
/-- `ζ⁻¹ (r ≠ 0) = W₁ ∩ V`. -/
lemma infinityFactorZeta_preimage :
    infinityFactorZeta c z ⁻¹ᵁ infinityCoverBase k = infinityKernelOverlap z := by
  have hx := isUnit_comp_infinityFactorSource_ι_appTop (𝟙 (infinityFactorSource Y₀).toScheme)
  rw [Category.id_comp] at hx
  have hinv : IsUnit (Ring.inverse ((infinityFactorSource Y₀).ι.appTop (relCoord Y₀))) := by
    rw [Ring.inverse_of_isUnit hx]
    exact (hx.unit⁻¹).isUnit
  rw [Scheme.preimage_basicOpen_top, infinityKernelOverlap, infinityKernelOpen,
    Scheme.preimage_basicOpen_top, infinityFactorZeta,
    AffineSpace.homOfVector_appTop_coord, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ hinv, top_inf_eq]

omit [Fintype k] in
/-- `V₁` is the base change of `D(r)` along `ζ`. -/
lemma isPullback_infinityKernelOverlapZeta :
    IsPullback (infinityKernelOverlapZeta c z) (infinityKernelOverlap z).ι
      (infinityCoverBase k).ι (infinityFactorZeta c z) :=
  IsOpenImmersion.isPullback _ _ _ _ (infinityKernelOverlapZeta_ι c z).symm (by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, infinityFactorZeta_preimage])

omit [Fintype k] in
/-- On `V₁`, the function `x / z` is `1 / r` for `r = z / x`. -/
lemma infinityKernelOverlap_point_eq :
    ((infinityFactorSource Y₀).ι ∣_ infinityKernelOpen z) ≫ infinityKernelPoint c z =
      infinityKernelOverlapZeta c z ≫ infinityCoverBaseInv k := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · rw [Category.assoc, infinityKernelPoint_over, Category.assoc, infinityCoverBaseInv_over,
      infinityKernelOverlapZeta_ι_assoc, infinityFactorZeta_over,
      ← reassoc_of% (infinityKernelOverlap_ι_comp z)]
  · have ht := comp_infinityKernelPoint_appTop_mul c z
      ((infinityFactorSource Y₀).ι ∣_ infinityKernelOpen z)
    have hρ := comp_infinityCoverBaseInv_appTop_mul (infinityKernelOverlapZeta c z)
    have hr := comp_infinityFactorZeta_appTop_mul c z (infinityKernelOverlap z).ι
    have hz := isUnit_comp_infinityKernelOpen_ι_appTop z
      ((infinityFactorSource Y₀).ι ∣_ infinityKernelOpen z)
    rw [infinityKernelOverlapZeta_ι] at hρ
    rw [← reassoc_of% (infinityKernelOverlap_ι_comp z)] at ht hz
    rw [← infinityKernelOverlap_ι_comp z] at ht
    show (((infinityFactorSource Y₀).ι ∣_ infinityKernelOpen z) ≫
      infinityKernelPoint c z).appTop (lineCoord k) =
        (infinityKernelOverlapZeta c z ≫ infinityCoverBaseInv k).appTop (lineCoord k)
    refine hz.mul_right_cancel ?_
    linear_combination ht + (infinityKernelOverlapZeta c z ≫ infinityCoverBaseInv k).appTop
      (lineCoord k) * hr - ((infinityKernelOverlap z).ι ≫
        (infinityFactorSource Y₀).ι).appTop (relCoord Y₀) * hρ

omit [Finite T] in
/-- **The kernel over `W₁`.** For a character `ψ` with `ψ(a) - 1` a unit, the restriction of
`F = j_! ℒ_ψ(x / z)` to `W₁ = D(x)` is the `ψ`-isotypic component of `κ_* T`. -/
theorem nonempty_iso_upperStar_infinityKernelSheaf (ψ : AddChar k T) {a : k}
    (ha : IsUnit (ψ a - 1)) :
    Nonempty (((infinityFactorSource Y₀).ι)^*[ModuleCat.{u + 1} T].obj
        (infinityKernelSheaf c z ψ) ≅
      image (isotypicIdempotent (infinityFactorCoverMap c z) (infinityFactorCoverAction c z)
        (infinityFactorCoverAction_comp c z) ψ)) := by
  obtain ⟨e⟩ := nonempty_iso_lowerShriek_artinSchreierSheaf_infinityCoverBaseInv (Λ := T) ψ ha
  exact ⟨(lowerShriekBaseChangeIso (isPullback_morphismRestrict (infinityFactorSource Y₀).ι
      (infinityKernelOpen z)) _).symm ≪≫
    ((infinityKernelOverlap z).ι)_!open[ModuleCat.{u + 1} T].mapIso
      (((Etale.upperStarComp (ModuleCat.{u + 1} T)
          ((infinityFactorSource Y₀).ι ∣_ infinityKernelOpen z) (infinityKernelPoint c z)
          (infinityKernelOverlapZeta c z ≫ infinityCoverBaseInv k)
          (infinityKernelOverlap_point_eq c z).symm).app _).symm ≪≫
        (Etale.upperStarComp (ModuleCat.{u + 1} T) (infinityKernelOverlapZeta c z)
          (infinityCoverBaseInv k)).app _) ≪≫
    lowerShriekBaseChangeIso (isPullback_infinityKernelOverlapZeta c z) _ ≪≫
    (infinityFactorZeta c z)^*[ModuleCat.{u + 1} T].mapIso e ≪≫
    infinityFactorIsotypicIso c z ψ⟩

/-- **Local acyclicity at the points of `W₁`**, for a character `ψ` with `ψ(a) - 1` a unit. -/
theorem isLocallyAcyclicAtRelative_infinityKernelSheaf_of_source
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    (hF : LocallyAcyclicFiniteDirectImageStatement.{u})
    (hU : LocallyAcyclicUniversalHomeomorphismStatement.{u}) (ψ : AddChar k T) {a : k}
    (ha : IsUnit (ψ a - 1)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ (infinityFactorSource Y₀).toScheme) :
    IsLocallyAcyclicAtRelative (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) (x ≫ (infinityFactorSource Y₀).ι)
      (forgetSheaf (infinityKernelSheaf c z ψ)) := by
  obtain ⟨e⟩ := nonempty_iso_upperStar_infinityKernelSheaf c z ψ ha
  refine (hS (infinityFactorSource Y₀).ι (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) x _).1 ?_
  refine isLocallyAcyclicAtRelative_of_iso hR _ x (upperStarForgetSheafIso _ _ ≪≫
    (sheafCompose _ (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).mapIso e) ?_
  exact isLocallyAcyclicRelative_image_isotypicIdempotent_infinityFactor c z hR hF hU ψ Ω x

/-- **Local acyclicity at the points of `V`**, where the kernel is lisse. -/
theorem isLocallyAcyclicAtRelative_infinityKernelSheaf_of_open
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    (ψ : AddChar k T) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (v : Spec (.of Ω) ⟶ (infinityKernelOpen z).toScheme) :
    IsLocallyAcyclicAtRelative (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) (v ≫ (infinityKernelOpen z).ι)
      (forgetSheaf (infinityKernelSheaf c z ψ)) := by
  refine (hS (infinityKernelOpen z).ι (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) v _).1 ?_
  have := Scheme.IsLocallyConstantSheaf.upperStar (infinityKernelPoint c z)
    (artinSchreierSheaf ψ)
  let adj := openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} T)
    (infinityKernelOpen z).ι
  have : IsIso (adj.unit.app (infinityKernelLisse c z ψ)) := inferInstance
  refine isLocallyAcyclicAtRelative_of_iso hR _ v (upperStarForgetSheafIso _ _ ≪≫
    (sheafCompose _ (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).mapIso
      (asIso (adj.unit.app (infinityKernelLisse c z ψ))).symm) ?_
  exact isLocallyAcyclicRelative_forgetSheaf_of_smooth _ (ringChar T) ringChar_pos
    ringChar.Nat.cast_ringChar (isUnit_ringChar_appTop
      ((infinityKernelOpen z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c))
    (infinityKernelLisse c z ψ) Ω v

end Kernel

end Langlands.AlgebraicGeometry
