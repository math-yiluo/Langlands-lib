import Langlands.Endoscopy.Weighted.RegularToralCommuting
import Langlands.Ngo.ChevalleyCell
import Langlands.Ngo.ChevalleyTorus
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.GroupScheme.Lie.SelfCentralizing
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Rational conjugates commuting with a geometrically regular toral Lie vector: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.Ngo.Chevalley
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe u

namespace Langlands.Endoscopy.Weighted.RegularToralCommutingProof

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "iT" => p.inclusion.hom.hom

/-- The vectors of `Lie(G)(k)` that commute with a toral vector whose root values are all
nonzero are toral vectors. -/
theorem toral_of_lie_eq_zero {ξ : lieKernel p.torus.toGrp k}
    (hξ : ∀ i, ((Lie.characterValue (p.rootDatum.root i) ξ.val : (DualNumber k)ˣ) :
      DualNumber k).snd ≠ 0)
    {s : Additive (lieKernel G k)} (hs : ⁅toralVector p ξ, s⁆ = 0) :
    ∃ ζ : lieKernel p.torus.toGrp k, s = toralVector p ζ := by
  classical
  let := p.isConnectedReductive.smooth
  let L := Additive (lieKernel G k)
  have : Module.Finite k L := Lie.finite_lieKernel_of_smooth G
  let W := weightSpace p.inclusion
  let A := LieAlgebra.ad k L (toralVector p ξ)
  have he (χ : characterLattice p.torus) (v : L) (hv : v ∈ W χ) :
      A v = ((Lie.characterValue χ ξ.val : (DualNumber k)ˣ) : DualNumber k).snd • v :=
    GeometricLie.toral_bracket G p ξ χ v hv
  have hi := isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus p.inclusion
  let R := fun i => W (p.rootDatum.root i)
  let V := iSup R
  have htop : W 0 ⊔ V = ⊤ := by
    rw [eq_top_iff, ← hi.submodule_iSup_eq_top]
    refine iSup_le fun χ => ?_
    by_cases hbot : W χ = ⊥
    · change W χ ≤ _
      rw [hbot]
      exact bot_le
    by_cases hz : χ = 0
    · subst hz
      exact le_sup_left
    obtain ⟨i, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hz, hbot⟩)
    exact (le_iSup R i).trans le_sup_right
  have hcomap : V ≤ V.comap A := by
    refine iSup_le fun i w hw => ?_
    rw [Submodule.mem_comap, he _ w hw]
    exact V.smul_mem _ (le_iSup R i hw)
  have hmap : V ≤ V.map A := by
    refine iSup_le fun i w hw => ?_
    refine ⟨(((Lie.characterValue (p.rootDatum.root i) ξ.val : (DualNumber k)ˣ) :
      DualNumber k).snd)⁻¹ • w, le_iSup R i ((W _).smul_mem _ hw), ?_⟩
    rw [map_smul, he _ w hw, smul_smul, inv_mul_cancel₀ (hξ i), one_smul]
  let B := A.restrict (p := V) (q := V) hcomap
  have hBsurj : Function.Surjective B := by
    rintro ⟨y, hy⟩
    obtain ⟨v, hv, hAv⟩ := hmap hy
    exact ⟨⟨v, hv⟩, Subtype.ext hAv⟩
  have hBinj : Function.Injective B := LinearMap.injective_iff_surjective.mpr hBsurj
  have hAs : A s = 0 := hs
  have hsmem : s ∈ W 0 ⊔ V := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨s₀, hs₀, v, hv, rfl⟩ := Submodule.mem_sup.mp hsmem
  have hA0 : A s₀ = 0 := by
    rw [he 0 s₀ hs₀, Lie.characterValue_zero, Units.val_one, TrivSqZeroExt.snd_one, zero_smul]
  have hAv : A v = 0 := by
    rw [map_add, hA0, zero_add] at hAs
    exact hAs
  have hv0 : v = 0 := by
    have hB : B ⟨v, hv⟩ = 0 := Subtype.ext hAv
    have := hBinj (hB.trans (map_zero B).symm)
    exact congrArg Subtype.val this
  have hs0 : s₀ + v ∈ W 0 := by
    rw [hv0, add_zero]
    exact hs₀
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  let : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  let : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  obtain ⟨z, hz⟩ := Lie.zeroWeightMap_surjective_of_selfCentralizing p.inclusion
    (maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)
    ⟨_, hs0⟩
  refine ⟨z.toMul, ?_⟩
  have h : Lie.targetMapLinear p.inclusion k z = s₀ + v :=
    congrArg Subtype.val hz
  rw [← h]
  rfl

/-- A rational normalizer point of the split maximal torus acts on characters through an element
of the Weyl group of the pinned root datum. -/
private theorem normalizer_weyl (n : normalizerPoints p.inclusion) :
    ∃ w : p.rootDatum.weylGroup, ∀ χ : characterLattice p.torus,
      w • χ = (normalizingAut p.inclusion n).inv ≫ χ := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have himage := (weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1
  have hmem : weylAction p.inclusion n ∈ weylImage p.inclusion := ⟨n, rfl⟩
  rw [himage] at hmem
  obtain ⟨w, hw, he⟩ := Subgroup.mem_map.mp hmem
  exact ⟨⟨w, hw⟩, fun χ => DFunLike.congr_fun he χ⟩

/-- A point that intertwines no two distinct torus points over test schemes, and conjugates
one toral vector to another, identifies the two toral vectors. -/
private theorem equal_of_intertwining {A : Type u} [CommRing A] [Algebra k A]
    {ξ ζ : lieKernel p.torus.toGrp A} (g : Lie.AffinePoints G A)
    (h : ∀ (W : Over (Spec (CommRingCat.of k)))
      (i : W ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)))
      (a b : W ⟶ p.torus.toGrp.X), (i ≫ g) * (a ≫ iT) = (b ≫ iT) * (i ≫ g) → a = b)
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ζ) : ξ = ζ := by
  apply Subtype.ext
  have he := congrArg (fun v : Additive (lieKernel G A) => v.toMul.val) hg
  change Lie.constant G g * (ξ.val ≫ iT) * (Lie.constant G g)⁻¹ = ζ.val ≫ iT at he
  exact h _ ((algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k A A)).op) ξ.val ζ.val
    (mul_inv_eq_iff_eq_mul.mp he)

/-- Toral vectors conjugate under `G(k)` have toral coordinates related by a Weyl element. -/
theorem weyl_of_conjugate (g : Lie.AffinePoints G k) {ξ ζ : lieKernel p.torus.toGrp k}
    {x y : toralAlgebra k (characterLattice p.torus) →ₐ[k] k}
    (hx : IsToralTangent ξ x) (hy : IsToralTangent ζ y)
    (hg : adjoint G k g (toralVector p ξ) = toralVector p ζ) :
    ∃ w : p.rootDatum.weylGroup, x = y.comp (toralAction k p.rootDatum w) := by
  obtain ⟨n, hn⟩ := cell_intertwining p g
  obtain ⟨w, hw⟩ := normalizer_weyl p n
  obtain ⟨zeta, hzeta, ha⟩ := normalizer_action p n w hw hy
  have hξzeta : ξ = zeta := equal_of_intertwining p _ hn
    (by rw [map_mul, Module.End.mul_apply, hg, ha])
  subst hξzeta
  exact ⟨w, hx.unique hzeta⟩

/-- Only finitely many toral vectors are `G(k)`-conjugate to a given toral vector. -/
theorem finite_toral_conjugates (ξ : lieKernel p.torus.toGrp k) :
    {ζ : lieKernel p.torus.toGrp k |
      ∃ g : Lie.AffinePoints G k, adjoint G k g (toralVector p ξ) = toralVector p ζ}.Finite := by
  obtain ⟨e, he, -⟩ := toralTangent k p.torus p.isSplitTorus
  have : Finite p.rootDatum.weylGroup := finite_weylGroup _
  refine Set.Finite.of_finite_image ?_ (e k).injective.injOn
  refine (Set.finite_range fun w : p.rootDatum.weylGroup =>
    (e k ξ).comp (toralAction k p.rootDatum w⁻¹)).subset ?_
  rintro _ ⟨ζ, ⟨g, hg⟩, rfl⟩
  obtain ⟨w, hw⟩ := weyl_of_conjugate p g (he k ξ) (he k ζ) hg
  refine ⟨w, ?_⟩
  apply AlgHom.ext
  intro a
  have hm := congrArg (fun f => f a) (map_mul (toralAction k p.rootDatum) w w⁻¹)
  simp only [mul_inv_cancel, map_one, AlgHom.one_apply, AlgHom.mul_apply] at hm
  simp only [hw, AlgHom.comp_apply, ← hm]

end Langlands.Endoscopy.Weighted.RegularToralCommutingProof

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction RegularToralCommutingProof

/-- Only finitely many rational adjoint conjugates of a geometrically regular toral rational
Lie vector commute with it. -/
theorem regularToralCommutingFinite : RegularToralCommutingFiniteStatement.{u} := by
  intro F _ G _ _ x hx
  obtain ⟨K, _, _, p, ξ, hξ, g, hg⟩ := hx
  let E := Lie.kernelBaseChangeLieEquiv F K G
  let ext := lieKernelMapLinear G (Algebra.ofId F K)
  let Φ : Space G →
      Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) K) :=
    fun s => E.symm (adjoint G K g (ext s))
  have hinv (v : Additive (lieKernel G K)) : adjoint G K g⁻¹ (adjoint G K g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hΦinj : Function.Injective Φ := by
    intro a b h
    apply Lie.lieKernelMapLinear_base_injective F K G
    have h1 := congrArg (adjoint G K g⁻¹) (E.symm.injective h)
    rwa [hinv, hinv] at h1
  have hΦx : Φ x = toralVector p ξ := by
    change E.symm (adjoint G K g (GeometricLie.extend K G x).val) = _
    rw [hg]
    exact E.symm_apply_apply _
  have hΦlie (a b : Space G) : Φ ⁅a, b⁆ = ⁅Φ a, Φ b⁆ := by
    simp only [Φ, ext, Lie.lieKernelMapLinear_lie, Lie.adjoint_lie, LieEquiv.map_lie]
  have hΦzero : Φ 0 = 0 := by
    simp only [Φ, map_zero]
  have hΦorbit (s : Space G) (hs : s ∈ orbit (rationalPoints G) x) :
      ∃ m, Φ s = adjoint _ K m (toralVector p ξ) := by
    obtain ⟨h, rfl⟩ := hs
    let h' := Lie.affineMap G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G h)
    refine ⟨(Lie.affineBaseChangeEquiv F K G K).symm (g * h' * g⁻¹), ?_⟩
    have hE : E (adjoint _ K ((Lie.affineBaseChangeEquiv F K G K).symm (g * h' * g⁻¹))
        (toralVector p ξ)) =
        adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K)
          (adjoint G F (AffineWeil.sectionsCoeffEquiv F G h) x)) := by
      change Lie.kernelBaseChangeLinearEquiv F K G K (adjoint _ K _ (toralVector p ξ)) = _
      rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply, ← hg,
        adjoint_naturality]
      change adjoint G K (g * h' * g⁻¹) (adjoint G K g
          (lieKernelMapLinear G (Algebra.ofId F K) x)) =
        adjoint G K g (adjoint G K h' (lieKernelMapLinear G (Algebra.ofId F K) x))
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hinv]
    change E.symm (adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K)
      (adjoint G F (AffineWeil.sectionsCoeffEquiv F G h) x))) = _
    rw [← hE]
    exact E.symm_apply_apply _
  have hZ := finite_toral_conjugates p ξ
  refine Set.Finite.of_finite_image ((hZ.image (toralVector p)).subset ?_) hΦinj.injOn
  rintro _ ⟨s, ⟨hs, hsx⟩, rfl⟩
  obtain ⟨m, hm⟩ := hΦorbit s hs
  have hc : ⁅toralVector p ξ, Φ s⁆ = 0 := by
    rw [← hΦx, ← lie_skew, ← hΦlie, hsx, hΦzero, neg_zero]
  obtain ⟨ζ, hζ⟩ := toral_of_lie_eq_zero p hξ hc
  exact ⟨ζ, ⟨m, hm ▸ hζ⟩, hζ.symm⟩

end Langlands.Endoscopy.Weighted.RationalLie
