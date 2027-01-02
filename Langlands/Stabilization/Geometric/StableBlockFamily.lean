import Langlands.Stabilization.Geometric.StablePlaceClass
import Langlands.Stabilization.Geometric.LeviStableFamilyTrace
import Langlands.Stabilization.Geometric.StableLeviTraceValues

/-! # Stable Levi families at a singular global distribution -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests LeviMeasuredPlaces GermTensor LeviFamily
attribute [local instance] FullTestProducts.points_nonempty

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ξ : Z.Character} {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {K₀ : ArchCompact Z V} {φ : V → HaarFrame.{u}} {hξ : ξ.IsUnitary} {U : HaarFamily Z V}
    {ζ : W.Character} {K : ArchCompact W V} {frame : V → HaarFrame.{u}} {hζ : ζ.IsUnitary}
    {P : HaarFamily W V} {l : GlobalLeviEmbedding M G}
    {M₀ G₀ : GroupScheme (Spec (CommRingCat.of F))} {m : M₀ ⟶ G₀}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : V → EndoscopicHeights E}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    {δ : ↥B.Δ}

local instance blockFamilyDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _
local notation "H" => heckeProducts ξ hV K₀
local notation "σ" => U.transfer K₀ φ hξ
local notation "s" => ellipticPlaces m a
local notation "O" => P.fibreTests K frame hζ
local notation "A" => BlockDist frame hζ K P (Sigma.fst (Subtype.val δ))

variable (D : StableFamilyData m a (U.transfer K₀ φ hξ)
      (∀ i, BlockDist frame hζ K P δ.val.1 i))
    (J J' : ∀ i, Submodule ℂ (Factors ξ K₀ i))
    (b : ∀ i, Factors ξ K₀ i →ₗ[ℂ] (P.fibreTests K frame hζ i).Q)
    (d : ∀ v : ↥(ellipticPlaces m a), J' v →ₗ[ℂ] (P.fibreTests K frame hζ v).Q)

/-- Local identifications on the block. The single exceptional entry includes
its splitting weight. The other entries are compared only on the zero spaces. -/
structure BlockMatch (D : StableFamilyData m a (σ) (∀ i, (A) i))
    (J J' : ∀ i, Submodule ℂ (Factors ξ K₀ i))
    (b : ∀ i, Factors ξ K₀ i →ₗ[ℂ] ((O) i).Q) (d : ∀ v : ↥(s), J' v →ₗ[ℂ] ((O) v).Q) : Prop where
  domain : J' = EpsilonData.stableDomain (σ) J D.principal
  ordinary : ∀ (j : ∀ i, (A) i) i (x : J i), D.W i (D.A.base i) (D.loc j i) x.val = (j i).val (b i x.val)
  exceptional : ∀ (j : ∀ i, (A) i) (v : ↥(s)) (x : J' v),
    stableWeight D.principal D.d D.k (D.A.single v) *
      (if D.principal then D.W v (D.A.full v) (D.loc j v) x.val
       else D.W v (D.A.full v) (D.loc j v) x.val - D.R v (D.A.full v) (D.loc j v) x.val) =
        (j v).val (d v x)

variable (hb : ∀ i x, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i x))
    (hd : ∀ (v : ↥(ellipticPlaces m a)) x,
      (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v (d v x))
    (hD : BlockMatch (δ := δ) D J J' b d)

include hD in
theorem blockFamily_product (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i)
    (hu : ∃ i, unstableAt K₀ U i (f i)) :
    LinearMap.pi (D.form (H).evaluation) ((H).prod f) =
      blockValues frame hζ l (s) K P δ.val.1 (P.placeClass K frame hζ l (s) J' b d hb hd f) := by
  obtain ⟨he,eb,ed⟩ := hD
  subst J'
  obtain ⟨u₀,hu⟩ := hu
  have hz := (U.transfer_zero K₀ φ hξ u₀ (f u₀)).mpr hu
  have he : LinearMap.pi (D.form (H).evaluation) ((H).prod f) = fun j => D.value j f :=
    funext fun j => D.form_product (H).evaluation j f
  rw [he]
  refine placeClass_split frame hζ l (s) _ b d hb hd δ (D.epsilon J) f _
    (D.splits J f u₀ hz) ((D.epsilon J).allowed_stable (σ) (D.base_stable J) hf ⟨u₀,hz⟩)
    (fun j i => eb j i ⟨f i,hf i⟩) ?_
  intro j v hv
  specialize ed j v ⟨f v,hv⟩
  by_cases h : D.principal <;> simpa only [StableFamilyData.epsilon,LinearMap.pi_apply,
    LinearMap.smul_apply,LinearMap.domRestrict_apply,LinearMap.sub_apply,smul_eq_mul,
    h,ite_true,ite_false] using ed

variable (g : U.unstableSource hV K₀ φ hξ J →ₗ[ℂ] P.LeviQ K frame hζ l (ellipticPlaces m a))
    (hg : ∀ f (hf : ∀ i, f i ∈ J i) (hu : ∃ i, unstableAt K₀ U i (f i)),
      g ⟨(heckeProducts ξ hV K₀).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩ =
        P.placeClass K frame hζ l (ellipticPlaces m a) J' b d hb hd f)

include hD hg in
theorem blockFamily_values (x : U.unstableSource hV K₀ φ hξ J) :
    LinearMap.pi (D.form (H).evaluation) x.val = blockValues frame hζ l (s) K P δ.val.1 (g x) := by
  let e := (LinearMap.pi (D.form (H).evaluation)).domRestrict (U.unstableSource hV K₀ φ hξ J) -
    (blockValues frame hζ l (s) K P δ.val.1).comp g
  have h : U.unstableSource hV K₀ φ hξ J ≤
      (LinearMap.ker e).map (U.unstableSource hV K₀ φ hξ J).subtype := by
    conv_lhs => rw [unstableSource_eq]
    apply products_le.mpr
    rintro f ⟨hf,hu⟩
    refine ⟨⟨_,U.unstable_mem hV K₀ φ hξ J f hf hu⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    unfold e
    rw [LinearMap.sub_apply,LinearMap.domRestrict_apply,LinearMap.comp_apply,
      hg f hf hu,sub_eq_zero]
    exact blockFamily_product (δ := δ) D J J' b d hb hd hD f hf hu
  obtain ⟨y,hy,ey⟩ := h x.property
  have ex : y = x := Subtype.ext ey
  subst y
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hy)

variable (N : B.RegularNormalization) (hw : P.OnLifts N)
    (hp : ∀ i, (ellipticPlaces m a) ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

/-- Contract the family of tuple expansions by a fixed extension of the
singular distribution. Only the restriction to the unstable source is intrinsic. -/
def blockFamily (hw : P.OnLifts N) (hp : ∀ i, (s) ⊆ M.splittingCoordinates i (l.map i) V)
    (c : l.Center Z W) : (H).space →ₗ[ℂ] ℂ :=
  (block_factor N hw δ frame hζ l (s) hp c).choose.comp (LinearMap.pi (D.form (H).evaluation))

include hD hg in
theorem blockFamily_extension (α : ((∀ i, (A) i) → ℂ) →ₗ[ℂ] ℂ)
    (hα : ∀ y, α (blockValues frame hζ l (s) K P δ.val.1 y) = leviForm N δ frame hζ l (s) hp c hw y)
    (x : U.unstableSource hV K₀ φ hξ J) :
    α (LinearMap.pi (D.form (H).evaluation) x.val) = leviForm N δ frame hζ l (s) hp c hw (g x) := by
  rw [blockFamily_values (δ := δ) D J J' b d hb hd hD g hg x,hα]

include hD hg in
theorem blockFamily_apply (x : U.unstableSource hV K₀ φ hξ J) :
    blockFamily (δ := δ) D N hw hp c x.val = leviForm N δ frame hζ l (s) hp c hw (g x) :=
  blockFamily_extension (δ := δ) D J J' b d hb hd hD g hg N hw hp c _
    (block_factor N hw δ frame hζ l (s) hp c).choose_spec x

end Langlands.Stabilization.Geometric.HaarFamily
