import Langlands.Endoscopy.TransferFactor.WeilDeltaIComparison
import Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof

/-! # Construction of the splitting cocycle from a rational pinning -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Splitting

open LocalDuality

universe u

section Split

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

private theorem braid_one {M : Type*} [Group M] {n x y : M} (hn : n = y * x * y)
    (hy : n⁻¹ * x * n = y) : n = x * y * x := by
  have he : x * n = n * y := by rw [← hy]; group
  rw [hn] at he ⊢
  apply mul_right_cancel («b» := y)
  rw [← he]
  group

theorem titsSimple (a : p.base.support) : IsSimpleTitsElement p a (p.titsNormalizerPoint a).val := by
  let x := p.normalizedSimpleRootParametrizations a
  refine ⟨x.hom, x.linked.negative, SimpleTitsComparison.isNormalizedRootHom_hom p x,
    x.linked.negative_equivariant, ?_, (p.titsNormalizerPoint a).property⟩
  exact braid_one (p.titsNormalizerPoint_eq_negPoint a) (p.titsNormalizerPoint_inv_conj_unitPoint a)

theorem titsSection {n : p.rootDatum.weylGroup → normalizerPoints p.inclusion}
    (hn : IsCanonicalTitsSection p n) (w : p.rootDatum.weylGroup) :
    IsTitsElement p w (n w).val := by
  obtain ⟨l, rfl, hl⟩ := hn.1 w
  refine ⟨l, l.map (fun a => (p.titsNormalizerPoint a).val), rfl, hl, ?_, ?_⟩
  · clear hl
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons (titsSimple p a) ih
  · rw [hn.2.1 l hl]
    exact (map_list_prod (normalizerPoints p.inclusion).subtype
      (l.map p.titsNormalizerPoint)).trans (by rw [List.map_map]; rfl)

end Split

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsAlgClosed K]

local notation "b" => algebraBaseMap F K
local notation "BC" => GroupScheme.baseChange b
local notation "BTC" => CommGroupScheme.baseChange b
local notation "coeff" => CommAlgCat.of F K

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

variable [IsAffineHom G.X.hom]

private local instance : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable (d : GaloisPinningData F K G)

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "pin" => d.toSplitPinning
private local instance : Mono (pin).inclusion.hom.hom.left := (pin).isMaximalTorus.2.1.mono

variable {i : T.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e e' : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}

omit [IsSepClosure F K] in
theorem conjugator [Smooth G.X.hom] (hi : IsMaximalTorus i) :
    ∃ (h : affinePoints G coeff) (e : (pin).torus ≅ (BTC).obj T), IsConjugatingIso d i h e := by
  have := d.isConnectedReductive.smooth
  have := d.isConnectedReductive.connectedSpace
  obtain ⟨g, e, he⟩ := maximalTorusConjugacy K ((BC).obj G) (pin).torus ((BTC).obj T)
    (pin).inclusion ((BC).map i) (pin).isMaximalTorus
    ((maximalTorusBaseChange F K G T i hi.1 hi.2.1).mp hi)
  refine ⟨basePoints F K G g, e, fun t => ?_⟩
  rw [← he, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    ConjugatingIsoRoots.constantPoint_self, map_mul, map_mul, map_inv]

variable (n : d.toSplitPinning.rootDatum.weylGroup → normalizerPoints d.toSplitPinning.inclusion)

theorem galois_coset [Smooth G.X.hom] (he : IsConjugatingIso d i h e)
    (hn : IsCanonicalTitsSection (pin) n) (σ : K ≃ₐ[F] K) :
    ∃ (w : (pin).rootDatum.weylGroup) (t : rationalPoints (pin).torus.toGrp),
      h⁻¹ * (σ • h) = basePoints F K G (n w).val * embed d t := by
  have : Infinite K := _root_.infinite_of_isSepClosed K
  have hh := exists_conjugatingIso_of_rationalPoints i d (σ • h)
    (isMaximalTorus_baseChange_of_isConjugatingIso d he)
  obtain ⟨e', he'⟩ := hh (fun z => by
    obtain ⟨x, hx⟩ := exists_embed_of_isConjugatingIso d he (σ⁻¹ • z)
    have hx' := congrArg (fun y => σ • y) hx
    rw [smul_target, smul_inv_smul, smul_mul', smul_mul', smul_inv', embed_apply, smul_target] at hx'
    let y := (basePoints F K d.torus.toGrp).symm (σ • basePoints F K d.torus.toGrp x)
    refine ⟨y, ?_⟩
    change (σ • h) * embed d y * (σ • h)⁻¹ = _
    rw [embed_apply, show basePoints F K d.torus.toGrp y = _ from
      (basePoints F K d.torus.toGrp).apply_symm_apply (σ • basePoints F K d.torus.toGrp x)]
    exact hx'.symm)
  exact relative_coset d n pinnedNormalizerCosets he he' (titsWordComparison.1 K _ (pin) n hn)

variable [LocallyOfFiniteType G.X.hom]

omit [IsSepClosure F K] [IsAlgClosed K] in
private theorem weyl_mul [Infinite K] (hi : IsMaximalTorus i) (he : IsConjugatingIso d i h e)
    (hn : IsCanonicalTitsSection (pin) n) (w : (K ≃ₐ[F] K) → (pin).rootDatum.weylGroup)
    (t : (K ≃ₐ[F] K) → rationalPoints (pin).torus.toGrp)
    (hw : ∀ σ : K ≃ₐ[F] K, h⁻¹ * (σ • h) = basePoints F K G (n (w σ)).val * embed d (t σ))
    (σ τ : K ≃ₐ[F] K) (v : (pin).rootDatum.weylGroup)
    (hv : v.val = d.galoisAction σ * (w τ).val * (d.galoisAction σ)⁻¹) :
    w (σ * τ) = w σ * v := by
  have ha := titsWordComparison.1 K _ (pin) n hn
  have hr (s : K ≃ₐ[F] K) := relative_action d hi he he s (n (w s)) (t s) (hw s) (w s) (ha (w s))
  apply Subtype.ext
  apply mul_right_cancel («b» := d.galoisAction (σ * τ))
  change (w (σ * τ)).val * _ = (w σ).val * v.val * _
  conv_rhs => rw [map_mul d.galoisAction]
  rw [hv, mul_assoc (w σ).val, mul_assoc (d.galoisAction σ * _),
    inv_mul_cancel_left]
  apply RootPairing.Equiv.weightHom_injective
  apply LinearEquiv.ext
  intro x
  obtain ⟨χ, rfl⟩ : ∃ χ : splitCharacters F K T, x = e.hom ≫ χ :=
    ⟨e.inv ≫ x, (Iso.hom_inv_id_assoc e x).symm⟩
  change (w (σ * τ)).val.weightEquiv (characterLattice.galoisRepresentation F K d.torus
    (σ * τ) (e.hom ≫ χ)) = (w σ).val.weightEquiv
      (characterLattice.galoisRepresentation F K d.torus σ ((w τ).val.weightEquiv
        (characterLattice.galoisRepresentation F K d.torus τ (e.hom ≫ χ))))
  rw [hr, hr, hr, map_mul, Module.End.mul_apply]

/-- The corrected representatives give a locally constant splitting cocycle for any
family satisfying the a-data laws on the roots transported by `e`. -/
theorem splittingInvariant [Smooth G.X.hom] (hd : IsRationalSplitting d) (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (R : Finset (splitCharacters F K T))
    (hR : ∀ j, transportedRoot d e j ∈ R) (a : splitCharacters F K T → Kˣ)
    (ha : IsADatum (characterLattice.galoisRepresentation F K T) R a) :
    ∃ c, IsSplittingInvariant d i a c := by
  have : Infinite K := _root_.infinite_of_isSepClosed K
  obtain ⟨n, hn⟩ := canonicalTitsProduct K _ (pin)
  have hnw := titsWordComparison.1 K _ (pin) n hn
  have hgal := (titsWordComparison.2 simpleTitsComparison F K G d hd n hn).2
  choose w t hw using galois_coset d n he hn
  let A := a ∘ transportedRoot d e
  have hneg (j : d.rootIndex) : A (d.rootDatum.reflectionPerm j j) = -A j := by
    unfold A
    rw [Function.comp_apply, transported_neg]
    exact Units.ext (ha.neg _ (hR j))
  have hmul (σ τ : K ≃ₐ[F] K) : factor d n A (w (σ * τ)) =
      factor d n A (w σ) * (σ • factor d n A (w τ)) := by
    obtain ⟨v, hv, hsv⟩ := hgal σ (w τ)
    let B := A ∘ (w σ).val.indexEquiv
    have hB (j : d.rootIndex) : B ((d.galoisAction σ).indexEquiv j) =
        Units.map σ.toMonoidHom (A j) := by
      change a (transportedRoot d e ((w σ).val.indexEquiv ((d.galoisAction σ).indexEquiv j))) = _
      rw [← root_transport d hi he he σ (n (w σ)) (t σ) (hw σ) (w σ) (hnw _) j]
      exact Units.ext (ha.galois σ _ (hR j))
    rw [smul_factor d hd n σ (w τ) v hv hsv A B hB,
      factor_mul d n hn A B hneg (w σ) v (hnw _) (fun _ => rfl),
      weyl_mul d n hi he hn w t hw σ τ v hv]
  let zf := fun σ => comparisonPoint d n e (w σ) (t σ) A
  have hz (σ : K ≃ₐ[F] K) : affinePointsTarget T.toGrp i coeff (zf σ) =
      h * factor d n A (w σ) * (σ • h)⁻¹ := compare_point d n he _ _ (hw σ) A
  let z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp coeff) :=
    ⟨zf, fun σ τ => by
      apply target_injective hi
      rw [map_mul, ← smul_target, hz, hz, hz, hmul, smul_mul', smul_mul', smul_inv', mul_smul]
      group⟩
  have hlc : IsLocallyConstant z.val := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [(InnerFormGalois.isLocallyConstant_smul h).eventually_eq σ] with τ hτ
    change τ • h = σ • h at hτ
    have heq : (n (w τ)).val * rationalPoints.map (pin).inclusion (t τ) =
        (n (w σ)).val * rationalPoints.map (pin).inclusion (t σ) := by
      apply (basePoints F K G).injective
      rw [map_mul, map_mul]
      exact (hw τ).symm.trans ((congrArg (h⁻¹ * ·) hτ).trans (hw σ))
    have hwt := (pinnedNormalizerCosets K _ (pin) n hnw).2 _ _ _ _ heq
    change zf τ = zf σ
    apply target_injective hi
    rw [hz, hz, hτ, hwt]
  refine ⟨lcClass z hlc, z, hlc, ⟨h, e, he, fun σ => ?_⟩, rfl⟩
  refine ⟨w σ, (n (w σ)).val, t σ, titsSection (pin) hn _, hw σ, ?_⟩
  exact (hz σ).trans (cocycle_eq d hd hi he σ n (w σ) (hnw _) (t σ) (hw σ) a).symm

end Langlands.Endoscopy.TransferFactor.Splitting
