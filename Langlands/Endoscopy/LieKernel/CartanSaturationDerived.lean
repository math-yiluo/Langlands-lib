import Langlands.Endoscopy.LieKernel.CartanSaturationCenter
import Langlands.Algebra.ReductiveAdjointRank

/-! # Cartan parameters under central splitting -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation
open LieAlgebra Module Weighted Langlands.Algebra

universe u v
variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]

/-- A surjective map intertwining adjoints and detecting their kernels
preserves the adjoint determinant on the corresponding quotients. -/
lemma discriminant_of_projection {M : Type*} [LieRing M] [LieAlgebra F M]
    (p : L →ₗ[F] M) (hp : Function.Surjective p) (x : L) (y : M)
    (hk : (ad F L x).ker = (ad F M y).ker.comap p)
    (h : ∀ w, p (ad F L x w) = ad F M y (p w)) :
    lieDiscriminant F x = lieDiscriminant F y := by
  let A := ad F L x
  let B := ad F M y
  let q := A.ker.mapQ B.ker p hk.le
  have hq : Function.Bijective q := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      unfold q
      rw [Submodule.ker_mapQ, ← hk, Submodule.mkQ_map_self]
    · intro t
      obtain ⟨w, rfl⟩ := B.ker.mkQ_surjective t
      obtain ⟨u, rfl⟩ := hp w
      exact ⟨A.ker.mkQ u, rfl⟩
  let e := LinearEquiv.ofBijective q hq
  unfold lieDiscriminant
  dsimp only
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro t
  obtain ⟨v, rfl⟩ := e.surjective t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨w, rfl⟩ := A.ker.mkQ_surjective v
  exact congrArg B.ker.mkQ (h w)

local notation "Z" => LieAlgebra.center F L
local notation "D" => LieAlgebra.derivedSeries F L 1
local notation "E" => centerProdDerivedEquiv (K := F) (L := L)

lemma center_le_of_kernel {T : Submodule F L} {x : L} (hk : (ad F L x).ker = T) :
    (Z).toSubmodule ≤ T := fun _ hy => hk ▸ (LinearMap.mem_ker.mpr (hy x))

private lemma map_derived_mem (g : L ≃ₗ⁅F⁆ L) (x : D) : g x.val ∈ D := by
  exact LieIdeal.derivedSeries_map_le (f := g.toLieHom) 1
    (LieIdeal.mem_map (f := g.toLieHom) x.property)

/-- Restriction of an automorphism to the characteristic derived ideal. -/
def derivedAut (g : L ≃ₗ⁅F⁆ L) : D ≃ₗ⁅F⁆ D where
  toFun x := ⟨g x.val, map_derived_mem g x⟩
  invFun x := ⟨g.symm x.val, map_derived_mem g.symm x⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add g x.val y.val)
  map_smul' a x := Subtype.ext (map_smul g a x.val)
  map_lie' {x y} := Subtype.ext (g.map_lie x.val y.val)

variable [FiniteDimensional F L] [IsKilling F (L ⧸ LieAlgebra.center F L)]

lemma ker_ad_derived (x : L) : (ad F L x).ker =
    (ad F D (derivedPart x)).ker.comap (derivedPart (K := F)).toLinearMap := by
  ext w
  rw [ad_eq_comp_derivedPart]
  change ((ad F D (derivedPart x) (derivedPart w) : D) : L) = 0 ↔
    ad F D (derivedPart x) (derivedPart w) = 0
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

lemma discriminant_derived (x : L) :
    lieDiscriminant F x = lieDiscriminant F (derivedPart (K := F) x) := by
  refine discriminant_of_projection (derivedPart (K := F)).toLinearMap
    derivedPart_surjective x _ (ker_ad_derived x) ?_
  intro w
  exact LieHom.map_lie _ _ _

variable {T : Submodule F L}
local notation "T'" => Submodule.comap (LieHom.toLinearMap (LieIdeal.incl D)) T

/-- Splitting of the parameter subspace along the centre. -/
def splitParam (ht : (Z).toSubmodule ≤ T) : (Z × T') ≃ₗ[F] T := by
  let f : (Z × T') →ₗ[F] T :=
    { toFun := fun p => ⟨E (p.1, p.2.val), T.add_mem (ht p.1.property) p.2.property⟩
      map_add' := fun x y => Subtype.ext (map_add E (x.1, x.2.val) (y.1, y.2.val))
      map_smul' := fun a x => Subtype.ext (map_smul E a (x.1, x.2.val)) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    have hh := congrArg Subtype.val h
    have he : (x.1, x.2.val) = (y.1, y.2.val) := (E).injective hh
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact Prod.ext h1 (Subtype.ext h2)
  · intro x
    obtain ⟨⟨z, w⟩, h⟩ := (E).surjective x.val
    change E (z, w) = x.val at h
    have hw : (w : L) ∈ T := by
      have hsum : (z : L) + (w : L) ∈ T := by
        change E (z, w) ∈ T
        rw [h]
        exact x.property
      simpa using T.sub_mem hsum (ht z.property)
    exact ⟨(z, ⟨w, hw⟩), Subtype.ext h⟩

lemma splitParam_val (ht : (Z).toSubmodule ≤ T) (p : Z × T') :
    (splitParam ht p).val = E (p.1, p.2.val) := rfl

lemma ker_splitParam (ht : (Z).toSubmodule ≤ T) (z : Z) (x : T')
    (hk : (ad F L (splitParam ht (z, x)).val).ker = T) :
    (ad F D x.val).ker = T' := by
  rw [splitParam_val, ker_ad_derived, derivedPart_centerProdDerivedEquiv] at hk
  ext w
  change w ∈ (ad F D x.val).ker ↔ (w : L) ∈ T
  have he : (w : L) ∈ T ↔ derivedPart (K := F) (w : L) ∈ (ad F D x.val).ker := by
    exact Iff.of_eq (congrArg (fun A : Submodule F L => (w : L) ∈ A) hk.symm)
  rw [he, derivedPart_coe]

lemma sat_splitParam [IsKilling F D] (ht : (Z).toSubmodule ≤ T) {B : Set T}
    (p : Z × D) (hp : E p ∈ sat F (T.subtype '' B)) :
    ∃ x : T', splitParam ht (p.1, x) ∈ B ∧
      p.2 ∈ sat F {x.val} := by
  obtain ⟨_, ⟨y, hy, rfl⟩, g, hg, he⟩ := hp
  obtain ⟨⟨z, x⟩, rfl⟩ := (splitParam ht).surjective y
  have hpair : (z, derivedAut g x.val) = p := by
    apply (E).injective
    change g (E (z, x.val)) = E p at he
    rw [centerProdDerivedEquiv_apply, map_add, hg z.val z.property] at he
    exact he
  subst p
  refine ⟨x, hy, x.val, rfl, derivedAut g, ?_, rfl⟩
  intro c hc
  rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hc
  rw [hc, map_zero]

end Langlands.Endoscopy.LieKernel.CartanSaturation
