import Langlands.Endoscopy.TransferFactor.SplittingFactors
import Langlands.Endoscopy.TransferFactor.PinnedNormalizerCosets

/-! # Comparison of two conjugating points for the splitting invariant -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Splitting

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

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

variable [Infinite K]

/-- The relative normalizer element acts by the indicated Weyl element on
characters after applying the pinned Galois action. -/
theorem relative_action (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i h' e')
    (σ : K ≃ₐ[F] K) (g : normalizerPoints (pin).inclusion) (t : rationalPoints (pin).torus.toGrp)
    (hg : h⁻¹ * (σ • h') = basePoints F K G g.val * embed d t)
    (w : (pin).rootDatum.weylGroup) (hw : weylAction (pin).inclusion g = w.val.weightEquiv)
    (χ : splitCharacters F K T) :
    w.val.weightEquiv (characterLattice.galoisRepresentation F K d.torus σ (e'.hom ≫ χ)) =
      e.hom ≫ characterLattice.galoisRepresentation F K T σ χ := by
  rw [character_transport d hi he he' σ g t hg χ, ← hw]
  change (normalizingAut (pin).inclusion g).inv ≫
    (normalizingAut (pin).inclusion g).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]

variable (n : d.toSplitPinning.rootDatum.weylGroup →
    normalizerPoints d.toSplitPinning.inclusion)

variable [LocallyOfFiniteType G.X.hom] in
theorem relative_weyl (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i h' e')
    (ha : ∀ w, weylAction (pin).inclusion (n w) = w.val.weightEquiv)
    (σ : K ≃ₐ[F] K) (w w' u₀ v : (pin).rootDatum.weylGroup)
    (t t' s : rationalPoints (pin).torus.toGrp)
    (hw : h⁻¹ * (σ • h) = basePoints F K G (n w).val * embed d t)
    (hw' : h'⁻¹ * (σ • h') = basePoints F K G (n w').val * embed d t')
    (hu₀ : h⁻¹ * h' = basePoints F K G (n u₀).val * embed d s)
    (hv : v.val = d.galoisAction σ * u₀.val * (d.galoisAction σ)⁻¹) :
    w * v = u₀ * w' := by
  have hm (χ : splitCharacters F K T) : u₀.val.weightEquiv (e'.hom ≫ χ) = e.hom ≫ χ := by
    have ha' := relative_action d hi he he' 1 (n u₀) s (by rwa [one_smul]) u₀ (ha u₀) χ
    simpa only [map_one, Module.End.one_apply] using ha'
  apply Subtype.ext
  refine mul_right_cancel («b» := d.galoisAction σ) ?_
  change w.val * v.val * _ = u₀.val * w'.val * _
  rw [hv, mul_assoc w.val, inv_mul_cancel_right]
  apply RootPairing.Equiv.weightHom_injective
  apply LinearEquiv.ext
  intro x
  obtain ⟨χ, rfl⟩ : ∃ χ : splitCharacters F K T, x = e'.hom ≫ χ :=
    ⟨e'.inv ≫ x, (Iso.hom_inv_id_assoc e' x).symm⟩
  change w.val.weightEquiv (characterLattice.galoisRepresentation F K d.torus σ
    (u₀.val.weightEquiv (e'.hom ≫ χ))) = u₀.val.weightEquiv (w'.val.weightEquiv
      (characterLattice.galoisRepresentation F K d.torus σ (e'.hom ≫ χ)))
  rw [hm, relative_action d hi he he σ (n w) t hw w (ha w),
    relative_action d hi he' he' σ (n w') t' hw' w' (ha w'), hm]

theorem relative_coset (hcos : PinnedNormalizerCosetsStatement.{u})
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i h' e')
    (ha : ∀ w, weylAction (pin).inclusion (n w) = w.val.weightEquiv) :
    ∃ (u₀ : (pin).rootDatum.weylGroup) (s : rationalPoints (pin).torus.toGrp),
      h⁻¹ * h' = basePoints F K G (n u₀).val * embed d s := by
  let g := (basePoints F K G).symm (h⁻¹ * h')
  let τ := e'.trans e.symm
  have hcon (x : rationalPoints (pin).torus.toGrp) :
      g * rationalPoints.map (pin).inclusion x * g⁻¹ =
        rationalPoints.map (pin).inclusion (rationalPoints.map (CommGroupScheme.groupHom τ.hom) x) := by
    let y := rationalPoints.map (CommGroupScheme.groupHom τ.hom) x
    have hy : rationalPoints.map (CommGroupScheme.groupHom e.hom) y =
        rationalPoints.map (CommGroupScheme.groupHom e'.hom) x := by
      change (x ≫ (CommGroupScheme.groupHom e'.hom).hom.hom ≫
        (CommGroupScheme.groupHom e.inv).hom.hom) ≫ (CommGroupScheme.groupHom e.hom).hom.hom = _
      rw [Category.assoc, Category.assoc]
      have hcancel := congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom) e.inv_hom_id
      change (CommGroupScheme.groupHom e.inv).hom.hom ≫ (CommGroupScheme.groupHom e.hom).hom.hom =
        𝟙 _ at hcancel
      rw [hcancel, Category.comp_id]
      rfl
    have hc := conjugating d he y
    rw [hy, conjugating d he'] at hc
    apply (basePoints F K G).injective
    rw [map_mul, map_mul, map_inv, show basePoints F K G g = h⁻¹ * h' from
      MulEquiv.apply_symm_apply _ _]
    change h⁻¹ * h' * embed d x * (h⁻¹ * h')⁻¹ = embed d y
    calc
      _ = h⁻¹ * (h' * embed d x * h'⁻¹) * h := by group
      _ = _ := by rw [hc]; group
  obtain ⟨u₀, s, hs⟩ := (hcos K _ (pin) n ha).1 g τ hcon
  refine ⟨u₀, s, ?_⟩
  have heq := congrArg (basePoints F K G) hs
  rw [map_mul, show basePoints F K G g = h⁻¹ * h' from MulEquiv.apply_symm_apply _ _] at heq
  exact heq

/-- The torus point used to compare two conjugating points with relative position
`n u₀ * s`. Its image in the ambient group is computed in `compare_point`. -/
def comparisonPoint (e : (pin).torus ≅ (BTC).obj T)
    (u₀ : (pin).rootDatum.weylGroup) (s : rationalPoints (pin).torus.toGrp)
    (A : d.rootIndex → Kˣ) : affinePoints T.toGrp coeff :=
  basePoints F K T.toGrp (rationalPoints.map (CommGroupScheme.groupHom e.hom)
    (torusPart (pin) A u₀ * rationalPoints.map (CommGroupScheme.groupHom
      (normalizingAut (pin).inclusion (n u₀)).hom) s⁻¹))

private theorem compare_point_group {M : Type*} [Group M] (h h' x g t : M)
    (ht : h⁻¹ * h' = g * t) :
    h * (x * (g * t⁻¹ * g⁻¹)) * h⁻¹ = h * (x * g) * h'⁻¹ := by
  rw [show h' = h * (g * t) by rw [← ht, mul_inv_cancel_left]]
  group

omit [Infinite K] in
theorem compare_point (he : IsConjugatingIso d i h e)
    (u₀ : (pin).rootDatum.weylGroup) (s : rationalPoints (pin).torus.toGrp)
    (hu₀ : h⁻¹ * h' = basePoints F K G (n u₀).val * embed d s) (A : d.rootIndex → Kˣ) :
    affinePointsTarget T.toGrp i coeff (comparisonPoint d n e u₀ s A) =
      h * factor d n A u₀ * h'⁻¹ := by
  rw [comparisonPoint, conjugating d he, factor_eq, map_mul, ← conj_embed, map_inv]
  exact compare_point_group _ _ _ _ _ hu₀

variable [LocallyOfFiniteType G.X.hom]

private theorem comparison_mul {M : Type*} [Group M] (x y x' y' a₁ a₂ a₃ a₄ : M)
    (ha : a₁ * a₂ = a₃ * a₄) :
    x' * a₄ * y'⁻¹ = (x * a₃ * x'⁻¹)⁻¹ * (x * a₁ * y⁻¹) * (y * a₂ * y'⁻¹) := by
  calc
    _ = x' * a₃⁻¹ * (a₃ * a₄) * y'⁻¹ := by group
    _ = _ := by rw [← ha]; group

/-- Independence of the splitting class from the conjugating point, the
isomorphism and all coefficient values off the transported roots. -/
theorem compare_classes (hcos : PinnedNormalizerCosetsStatement.{u})
    (hd : IsRationalSplitting d) (hi : IsMaximalTorus i)
    (hn : IsCanonicalTitsSection (pin) n)
    (ha : ∀ w, weylAction (pin).inclusion (n w) = w.val.weightEquiv)
    (htits : ∀ w x, IsTitsElement (pin) w x → ∃ v, x = (n v).val)
    (hgal : ∀ (σ : K ≃ₐ[F] K) w, ∃ v, v.val = d.galoisAction σ * w.val * (d.galoisAction σ)⁻¹ ∧
      σ • basePoints F K G (n w).val = basePoints F K G (n v).val)
    (R : Finset (splitCharacters F K T))
    (hR : ∀ (x : affinePoints G coeff) (f : (pin).torus ≅ (BTC).obj T),
      IsConjugatingIso d i x f → ∀ j, transportedRoot d f j ∈ R)
    (a a' : splitCharacters F K T → Kˣ)
    (hA : IsADatum (characterLattice.galoisRepresentation F K T) R a)
    (hA' : ∀ α ∈ R, a' α = a α)
    {c c' : TorusH1 F K T} (hc : IsSplittingInvariant d i a c)
    (hc' : IsSplittingInvariant d i a' c') : c = c' := by
  obtain ⟨z, hz, ⟨h, e, he, hzσ⟩, rfl⟩ := hc
  obtain ⟨z', hz', ⟨h', e', he', hzσ'⟩, rfl⟩ := hc'
  obtain ⟨u₀, s, hu₀⟩ := relative_coset d n hcos he he' ha
  let A := a ∘ transportedRoot d e
  let A' := a' ∘ transportedRoot d e'
  have hneg (j : d.rootIndex) : A (d.rootDatum.reflectionPerm j j) = -A j := by
    unfold A
    rw [Function.comp_apply, transported_neg]
    exact Units.ext (hA.neg _ (hR h e he j))
  have hrel (j : d.rootIndex) : A' j = A (u₀.val.indexEquiv j) := by
    have hr := root_transport d hi he he' 1 (n u₀) s (by rwa [one_smul]) u₀ (ha u₀) j
    rw [map_one, Module.End.one_apply, map_one] at hr
    exact (hA' _ (hR h' e' he' j)).trans (congrArg a hr)
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨comparisonPoint d n e u₀ s A, fun σ => ?_⟩
  obtain ⟨r, x, t, hr, hh, hzv⟩ := hzσ σ
  obtain ⟨r', x', t', hr', hh', hzv'⟩ := hzσ' σ
  obtain ⟨w, rfl⟩ := htits r x hr
  obtain ⟨w', rfl⟩ := htits r' x' hr'
  obtain ⟨v, hv, hsv⟩ := hgal σ u₀
  have hw := relative_weyl d n hi he he' ha σ w w' u₀ v t t' s hh hh' hu₀ hv
  let B := A ∘ w.val.indexEquiv
  have hB (j : d.rootIndex) : B ((d.galoisAction σ).indexEquiv j) = Units.map σ.toMonoidHom (A j) := by
    change a (transportedRoot d e (w.val.indexEquiv ((d.galoisAction σ).indexEquiv j))) = _
    rw [← root_transport d hi he he σ (n w) t hh w (ha w) j]
    exact Units.ext (hA.galois σ _ (hR h e he j))
  have hmul : factor d n A w * factor d n B v = factor d n A u₀ * factor d n A' w' := by
    rw [factor_mul d n hn A B hneg w v (ha w) (fun _ => rfl),
      factor_mul d n hn A A' hneg u₀ w' (ha u₀) hrel, hw]
  apply target_injective hi
  rw [map_mul, map_mul, map_inv, ← smul_target, compare_point d n he u₀ s hu₀ A,
    hzv, hzv', cocycle_eq d hd hi he σ n w (ha w) t hh a,
    cocycle_eq d hd hi he' σ n w' (ha w') t' hh' a', smul_mul', smul_mul', smul_inv',
    smul_factor d hd n σ u₀ v hv hsv A B hB]
  exact comparison_mul h (σ • h) h' (σ • h') _ _ _ _ hmul

end Langlands.Endoscopy.TransferFactor.Splitting
