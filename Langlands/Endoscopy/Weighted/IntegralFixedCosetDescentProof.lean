import Langlands.Endoscopy.Weighted.IntegralFixedCosetDescent
import Langlands.Ngo.Counting.CompletedLangProof
import Langlands.Ngo.Counting.CompletedFixedProof
import Langlands.Ngo.Counting.CompletedPointsProof
import Langlands.Ngo.Counting.PicardPoints
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.IntegralModel.SchematicClosure
import Langlands.GroupScheme.IntegralModel.IntegralPointAutomorphisms
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent
import Langlands.GroupScheme.Reductive.BaseChange

/-! # Descent of fixed hyperspecial cosets from the completed unramified extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion ValuativeRel

universe u

section Coefficients

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- Coefficient conjugation commutes with base changes of homomorphisms. -/
private theorem conjugate_map {G H : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H)
    (σ : L ≃ₐ[k] L) (s : rationalPoints (baseChanged k L G)) :
    rationalConjugate k L H σ
        (rationalPoints.map ((GroupScheme.baseChange (baseMap k L)).map f) s) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap k L)).map f)
        (rationalConjugate k L G σ s) := by
  apply (baseChangeCoeffEquiv k L H).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_rationalConjugate]
  exact DFunLike.congr_fun
    (G.affinePointsTarget_naturality f (CommAlgCat.ofHom σ.toAlgHom))
    (baseChangeCoeffEquiv k L G s)

/-- Extended rational points are fixed by coefficient conjugation. -/
private theorem conjugate_extend (G : GroupScheme (Spec (CommRingCat.of k)))
    (σ : L ≃ₐ[k] L) (x : rationalPoints G) :
    rationalConjugate k L G σ (rationalExtend k L G x) = rationalExtend k L G x := by
  apply (baseChangeCoeffEquiv k L G).injective
  simp only [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
    GaloisPoint.conjugate_extend]

end Coefficients

section GroupIdentities

variable {A B : Type*} [Group A] [Group B] (j : A →* B) (ρA : MulAut A) (ρB : MulAut B)

/-- If `j d * k` is fixed by an action compatible with `j`, then the cocycle `d⁻¹ ρ(d)`
maps to `k ρ(k)⁻¹`. -/
private theorem cocycle_of_fixed (hj : ∀ a, j (ρA a) = ρB (j a)) (d : A) (k : B)
    (h : ρB (j d * k) = j d * k) : j (d⁻¹ * ρA d) = k * (ρB k)⁻¹ := by
  rw [map_mul ρB] at h
  rw [map_mul, map_inv, hj, eq_mul_inv_of_mul_eq h]
  group

/-- A solution `b` of the Lang equation for the cocycle `d⁻¹ ρ(d)` makes `d b` fixed. -/
private theorem fixed_of_lang (d b : A) (hab : d⁻¹ * ρA d * ρA b = b) :
    ρA (d * b) = d * b :=
  calc ρA (d * b) = ρA d * ρA b := map_mul _ _ _
    _ = d * (d⁻¹ * ρA d * ρA b) := by group
    _ = d * b := by rw [hab]

private theorem coset_cancel (d b : A) (k : B) : (j (d * b))⁻¹ * (j d * k) = (j b)⁻¹ * k := by
  rw [map_mul]
  group

end GroupIdentities

section ValuedHom

variable {K E : Type u} [Field K] [Field E] [ValuativeRel K] [ValuativeRel E] [Algebra K E]
  [ValuativeExtension K E]

private theorem valuedHasExtension :
    (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E) where
  val_isEquiv_comap := by
    intro x y
    change ValuativeRel.valuation K x ≤ ValuativeRel.valuation K y ↔
      ValuativeRel.valuation E (algebraMap K E x) ≤ ValuativeRel.valuation E (algebraMap K E y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

local instance : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E) :=
  valuedHasExtension

variable {G H : GroupScheme (Spec (CommRingCat.of K))} {M : IntegralModel ↥𝒪[K] K G}
  {N : IntegralModel ↥𝒪[K] K H} {f : G ⟶ H}

/-- Extension of the integral coefficients of a homomorphism of integral models. -/
private def homBaseChangeValued (φ : M.Hom N f) :
    (M.baseChangeValued E).Hom (N.baseChangeValued E)
      ((GroupScheme.baseChange (Spec.algebraMap K E)).map f) where
  hom := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[K] ↥𝒪[E])).map φ.hom
  generic_comm := IntegralModel.baseChangeGenericIso_naturality M ↥𝒪[E] E N φ

/-- A closed embedding of integral models stays closed after extending the coefficients, so
the integral points of the source remain the preimage of those of the target. -/
private theorem baseChangeValued_integralPoints_eq_comap (φ : M.Hom N f)
    (hφ : IsClosedSubgroup φ.hom) :
    (M.baseChangeValued E).integralPoints = (N.baseChangeValued E).integralPoints.comap
      (rationalPoints.map ((GroupScheme.baseChange (Spec.algebraMap K E)).map f)) :=
  (homBaseChangeValued φ).integralPoints_eq_comap
    (IsClosedSubgroup.baseChange (Spec.algebraMap ↥𝒪[K] ↥𝒪[E]) hφ)

end ValuedHom

set_option hygiene false in
/-- The completed maximal unramified extension of the bound local field `F`. -/
local notation "L" => CompletedField F

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The fixed-coset assertion over `F` follows from the one over the completed maximal
unramified extension, by the integral Lang equation for the model of the neutral fixed
group. -/
theorem integralFixedCosetDescent : IntegralFixedCosetDescentStatement.{u} := by
  intro hU F _ _ _ _ _ G hG M hM hW α m hm hpm hαm hf D i hi j N e hN hcl hNpts x hx
  -- A lift of geometric Frobenius, its action on `L`, the fixed field and the Lang equation.
  obtain ⟨⟨Fr, hFr⟩, hlift⟩ := Ngo.Counting.completedPoints F
  have hFL := (hlift Fr hFr).1
  obtain ⟨_, -, hfix⟩ := (Ngo.Counting.completedFixed F).exists
  let σ : L ≃ₐ[F] L := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
  have hσfix : ∀ z : L, σ z = z → z ∈ Set.range (algebraMap F L) :=
    fun z hz => ((hfix Fr hFL).2 z).mp hz
  let : (valuation F).HasExtension (valuation L) := completedHasExtension F
  let : IsScalarTower ↥𝒪[F] ↥𝒪[L] L := IsScalarTower.of_algebraMap_eq' rfl
  have hσint : ∀ z : L, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L) :=
    completedFieldAut_integer F _
  -- Notation over `L`.
  let ρG := rationalConjugate F L G σ
  let ρD := rationalConjugate F L D σ
  let jL := rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map i)
  have hρG : ∀ g, ρG g ∈ (M.baseChangeValued L).integralPoints ↔
      g ∈ (M.baseChangeValued L).integralPoints :=
    M.mem_baseChange_integralPoints_rationalConjugate_iff ↥𝒪[L] L σ hσint
  have hext : ∀ g : rationalPoints G, rationalExtend F L G g ∈
      (M.baseChangeValued L).integralPoints ↔ g ∈ M.integralPoints :=
    M.mem_integralPoints_rationalExtend_iff_valued L
  -- The model of `D` over `𝒪_L` is the preimage of the model of `G`.
  have hcomapL := baseChangeValued_integralPoints_eq_comap (E := L) e hcl
  -- The Lang equation for the model of `D`.
  have : Smooth N.group.X.hom := hN.smooth
  have : ConnectedSpace (BaseChange.Unitary.integralSpecialFibre F N.group).X.left :=
    N.hasConnectedSpecialFibre_of_hasConnectedFibres
      (fun s => (hN.isConnectedReductive_residueFiber s).connectedSpace)
  -- `D` is affine, being the generic fibre of `N`.
  have : IsAffineHom N.genericFibre.X.hom :=
    inferInstanceAs (IsAffineHom
      (CategoryTheory.Limits.pullback.snd N.group.X.hom (Spec.algebraMap ↥𝒪[F] F)))
  have : IsAffine N.genericFibre.X.left := isAffine_of_isAffineHom N.genericFibre.X.hom
  let φ : D.X.left ≅ N.genericFibre.X.left :=
    { hom := N.genericIso.inv.hom.hom.left
      inv := N.genericIso.hom.hom.hom.left
      hom_inv_id := congrArg (fun f => f.hom.hom.left) N.genericIso.inv_hom_id
      inv_hom_id := congrArg (fun f => f.hom.hom.left) N.genericIso.hom_inv_id }
  have : IsAffine D.X.left := @IsAffine.of_isIso _ _ φ.hom φ.isIso_hom _
  -- Step over `L`.
  let xL := rationalExtend F L G x
  have hxL : xL⁻¹ * rationalPoints.map
      ((GroupScheme.baseChange (baseMap F L)).map α.asIso.hom) xL ∈
      (M.baseChangeValued L).integralPoints := by
    rw [← rationalExtend_map, ← map_inv, ← map_mul]
    exact (hext _).mpr hx
  obtain ⟨d, k, hk, hxdk⟩ :=
    hU F G hG M hM hW α m hm hpm hαm hf D i hi N e hN hcl hNpts xL hxL
  have hxdk' : xL = jL d * k := hxdk
  -- The cocycle `a = d⁻¹ σ(d)` is integral.
  have hxfix : ρG (jL d * k) = jL d * k := by
    rw [← hxdk']
    exact conjugate_extend G σ x
  let a := d⁻¹ * ρD d
  have hja : jL a = k * (ρG k)⁻¹ :=
    cocycle_of_fixed jL ρD ρG (fun d => (conjugate_map i σ d).symm) d k hxfix
  have hρk : ρG k ∈ (M.baseChangeValued L).integralPoints := (hρG k).mpr hk
  have ha : a ∈ (N.baseChangeValued L).integralPoints := by
    rw [hcomapL]
    change jL a ∈ (M.baseChangeValued L).integralPoints
    rw [hja]
    exact mul_mem hk (inv_mem hρk)
  obtain ⟨b, hb, hab⟩ := (Ngo.Counting.completedLang F Fr hFr).2 N 1 one_pos a ha
  rw [Function.iterate_one] at hab
  -- `d b` is fixed, hence rational.
  have hfixd : ρD (d * b) = d * b := fixed_of_lang ρD d b hab
  obtain ⟨d₀, hd₀⟩ := Ngo.Counting.exists_rationalExtend_of_fixedAut σ hσfix D (d * b) hfixd
  refine ⟨d₀, (j d₀)⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [← hext, map_mul, map_inv, rationalExtend_map, hd₀]
  change (jL (d * b))⁻¹ * xL ∈ _
  have hb' : jL b ∈ (M.baseChangeValued L).integralPoints := by
    rw [hcomapL] at hb
    exact hb
  rw [hxdk', coset_cancel jL d b k]
  exact mul_mem (inv_mem hb') hk

end Langlands.Endoscopy.Weighted
