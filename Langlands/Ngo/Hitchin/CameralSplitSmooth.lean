import Langlands.Ngo.Hitchin.CameralWallDensity
import Langlands.Ngo.Hitchin.CameralReducedProof
import Langlands.Ngo.ToralRegularTorsorProof

/-! # Generic smoothness over a split chart of the Hitchin base bundle -/

noncomputable section
universe u w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.TangentSmoothness RootPairing
namespace Langlands.Ngo.Hitchin.Wall

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {B U T C : Scheme.{u}}
local notation "K" => Spec (CommRingCat.of k)

private theorem off_wall {Z : Scheme.{u}} (f : T ⟶ C) [LocallyOfFinitePresentation f]
    (e : Z ⟶ C) (g : Z ⟶ B) [Smooth g] (V : C.Opens) [Etale (f ∣_ V)]
    (y : ↥(pullback f e)) (hy : f (pullback.fst f e y) ∈ V) :
    y ∈ (pullback.snd f e ≫ g).smoothLocus := by
  let W := e ⁻¹ᵁ V
  let A := pullback.snd f e ⁻¹ᵁ W
  have hA : y ∈ A := by
    change (pullback.snd f e ≫ e) y ∈ V
    rwa [← pullback.condition]
  have := CameralReducedProof.etale_restrict_pullbackSnd f e V
  have hs : Smooth (A.ι ≫ pullback.snd f e ≫ g) := by
    unfold A W
    rw [← Category.assoc, ← morphismRestrict_ι]
    infer_instance
  have h : (⟨y, hA⟩ : A) ∈ A.ι ⁻¹ᵁ (pullback.snd f e ≫ g).smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    exact Opens.mem_top _
  exact h

private lemma dense_compl {S : Type u} [CommRing S] [IsDomain S] {a : S} (ha : a ≠ 0) :
    Dense (wall a)ᶜ := by
  rw [dense_iff_inter_open]
  rintro V ho ⟨y, hy⟩
  let x : PrimeSpectrum S := ⟨⊥, inferInstance⟩
  have hx : x ⤳ y := (PrimeSpectrum.le_iff_specializes _ _).mp (bot_le (a := (y : PrimeSpectrum S).asIdeal))
  exact ⟨x, hx.mem_open ho hy, fun h => ha (Ideal.mem_bot.mp h)⟩

lemma smooth_affine {S : Type u} [CommRing S] [Algebra k S] {n : Type} [Finite n]
    (e : MvPolynomial n k ≃ₐ[k] S) : Smooth (Spec.algebraMap k S) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k S)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k S).Smooth
  rw [RingHom.smooth_algebraMap]
  exact Algebra.Smooth.of_equiv e

private theorem generic_of_jets [IsAlgClosed k] [IsLocallyNoetherian B]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [IsDomain S]
    {b : B ⟶ K} {u : U ⟶ K} [Smooth b] [Smooth u] [SmoothOfRelativeDimension 1 u]
    (p : R →ₐ[k] S) [Smooth (Spec.algebraMap k S)] [Smooth (Spec.algebraMap k R)]
    [IsFinite (sp p)] (V : (Spec (.of R)).Opens) [Etale (sp p ∣_ V)]
    {I : Type w} (a : I → S) (ha : ∀ i, Prime (a i))
    (hv : ∀ y : PrimeSpectrum S, (∀ i, y ∉ wall (a i)) → sp p y ∈ V)
    (hs : ∀ i, ∃ d : S, ¬a i ∣ d ∧ ∀ v : S →ₐ[k] k,
      v (a i) = 0 → v d ≠ 0 → ∃ t, Supplement p v t)
    (e : pullback b u ⟶ Spec (.of R)) (he : e ≫ Spec.algebraMap k R = pullback.fst b u ≫ b)
    (hg : ∀ (x : K ⟶ U) (hx : x ≫ u = 𝟙 _),
      Smooth (mark b x hx ≫ e) ∧ GeometricallyIrreducible (mark b x hx ≫ e))
    (hj : Jets (k := k) e) (y : ↥(pullback (sp p) e))
    (hy : (pullback.snd (sp p) e ≫ pullback.fst b u) y ∈ genericPoints B)
    [LocallyOfFinitePresentation (sp p)] :
    y ∈ (pullback.snd (sp p) e ≫ pullback.fst b u).smoothLocus := by
  have := smooth_at_variable_point b u e he (fun x hx => (hg x hx).1)
  refine smoothAtGeneric_of_wallDensity (pullback.snd (sp p) e) (pullback.fst b u)
    (pullback.fst (sp p) e) (pullback.fst (sp p) e).isOpenMap (fun i => wall (a i))
    (fun i => closed_wall _) (fun i => dense_compl (ha i).ne_zero) ?_ ?_ y hy
  · exact fun z hz => off_wall (sp p) e _ V z (hv _ hz)
  · exact fun i => hits_wall p e he (fun x hx => (hg x hx).2) hj _ (ha i) (hs i)

variable {I : Type w} [Finite I] {M : Type u} {N : Type z} [AddCommGroup M]
  [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
  [Module.Finite ℤ N] {P : RootDatum I M N} [P.IsReduced]

lemma smooth_base (b : P.Base) (h : GoodCharacteristic k b) : Smooth (toralBase k P).hom := by
  obtain ⟨F⟩ := toralPolynomiality k I M N P b h
  exact smooth_affine F.equiv

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] in
private lemma off_roots (y : PrimeSpectrum (toralAlgebra k M))
    (h : ∀ i, y ∉ wall (toralLinear k (P.root i))) :
    (toralCover k P).left y ∈ toralRegular k P := by
  classical
  let := Fintype.ofFinite I
  change (rootDiscriminant k P).val ∉ y.asIdeal
  rw [rootDiscriminant_val]
  intro hh
  obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
  exact h i hi

lemma cover_presentation (b : P.Base) (h : GoodCharacteristic k b) :
    LocallyOfFinitePresentation (toralCover k P).left := by
  have : Smooth (Spec.algebraMap k (toralInvariants k P)) := smooth_base b h
  have := smooth_affine (toralCoordinates k (Module.finBasis ℤ M)).symm
  exact locallyOfFinitePresentation_of_comp_eq _ (sp_base (toralInvariants k P).val)

/-- Smoothness above all generic parameters on an étale chart with both
frames, given interpolation and geometric irreducibility at fixed points. -/
theorem smooth_split [IsAlgClosed k] [IsLocallyNoetherian B]
    (b : P.Base) (h : GoodCharacteristic k b) {r : B ⟶ K} {u : U ⟶ K}
    [Smooth r] [Smooth u] [SmoothOfRelativeDimension 1 u]
    (e : pullback r u ⟶ (toralBase k P).left)
    (he : e ≫ (toralBase k P).hom = pullback.fst r u ≫ r)
    (hg : ∀ (x : K ⟶ U) (hx : x ≫ u = 𝟙 _),
      Smooth (mark r x hx ≫ e) ∧ GeometricallyIrreducible (mark r x hx ≫ e))
    (hj : Jets (k := k) (R := toralInvariants k P) e)
    (y : ↥(pullback (toralCover k P).left e))
    (hy : (pullback.snd (toralCover k P).left e ≫ pullback.fst r u) y ∈ genericPoints B)
    [LocallyOfFinitePresentation (toralCover k P).left] :
    y ∈ (pullback.snd (toralCover k P).left e ≫ pullback.fst r u).smoothLocus := by
  let p := (toralInvariants k P).val
  have : Smooth (Spec.algebraMap k (toralInvariants k P)) := smooth_base b h
  have := smooth_affine (toralCoordinates k (Module.finBasis ℤ M)).symm
  have := (weylOrderUnit k I M N P b h).1
  have : IsFinite (sp p) := (toralCoverFinite k M I N P).2
  have : Etale (sp p ∣_ toralRegular k P) := (toralRegularTorsorGraph k I M N P b h).2.2.1
  have : LocallyOfFinitePresentation (sp p) := ‹LocallyOfFinitePresentation (toralCover k P).left›
  exact generic_of_jets p (toralRegular k P) (fun i => toralLinear k (P.root i))
    (toralRootPrime k I M N P b h).1 off_roots (wall_supplement b h) e he hg hj y hy

end Langlands.Ngo.Hitchin.Wall
