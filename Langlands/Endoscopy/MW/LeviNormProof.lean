import Langlands.Endoscopy.MW.LeviNorm
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Transporting a norm by a twisted inclusion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor GaloisPointComparison

namespace LeviNorm

variable {F : Type u} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J}

/-- At one vertex of the torus square, the new conjugator is the product
of the change of pinning and the image of the old conjugator. -/
private theorem move {T T' : Type u} [Group T] [Group T']
    {S : T →* rationalPoints M} {S' : T' →* rationalPoints G}
    {s : T ≃* T'} {e : rationalPoints M} {e' : rationalPoints G}
    {i : rationalPoints M →* rationalPoints G} {j : rationalPoints M → rationalPoints G}
    (hm : ∀ a b, j (a * b) = i a * j b)
    (hc : ∀ a p, (rationalTwist α).conj (i a) (j p) = j ((rationalTwist β).conj a p))
    {x : rationalPoints G} {u : T'} (hs : ∀ t, i (S t) = x⁻¹ * S' (s t) * x)
    (he : j e = (rationalTwist α).conj x (S' u * e')) (t : T) (a : rationalPoints M) :
    (rationalTwist α).conj (x * i a) (S' (s t * u) * e') =
      j ((rationalTwist β).conj a (S t * e)) := by
  rw [TwistedSpace.conj_mul, ← hc, hm, hs, he, map_mul]
  congr 1
  change x⁻¹ * (S' (s t) * S' u * e') * rationalPoints.map α.hom x =
    x⁻¹ * S' (s t) * x * (x⁻¹ * (S' u * e') * rationalPoints.map α.hom x)
  group

local notation "Ω" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "up" => rationalExtend F (AlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)

namespace Inclusion
variable (L : Inclusion α β)

private theorem geom_eq (p : rationalPoints (geometricGroup M)) :
    L.geometric p = L.linear p * up G L.z := by
  rw [rationalExtend_eq_baseChangeBasePoint]
  rfl

private theorem geom_mul (a p : rationalPoints (geometricGroup M)) :
    L.geometric (a * p) = L.linear a * L.geometric p := by
  rw [geometric, geometric, map_mul, mul_assoc]

theorem geom_extend (p : rationalPoints M) :
    L.geometric (up M p) = up G (L.rational p) := by
  rw [geom_eq, rational, map_mul, GaloisPointComparison.rationalExtend_map F Ω L.i]

theorem geom_gal (σ : Ω ≃ₐ[F] Ω) (p : rationalPoints (geometricGroup M)) :
    gal G σ (L.geometric p) = L.geometric (gal M σ p) := by
  have h : gal G σ (L.linear p) = L.linear (gal M σ p) := rationalConjugate_naturality F Ω L.i σ p
  rw [geom_eq, map_mul, h, rationalConjugate_rationalExtend, geom_eq]

private theorem comp_linear {A B C : GroupScheme (Spec (CommRingCat.of F))}
    (i : A ⟶ B) (k : B ⟶ C) (a : rationalPoints (geometricGroup A)) :
    rationalPoints.map ((bc).map (i ≫ k)) a =
      rationalPoints.map ((bc).map k) (rationalPoints.map ((bc).map i) a) := by
  rw [Functor.map_comp, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
  rfl

theorem geom_conj (a p : rationalPoints (geometricGroup M)) :
    (rationalTwist (geometricTwist α)).conj (L.linear a) (L.geometric p) =
      L.geometric ((rationalTwist (geometricTwist β)).conj a p) := by
  have ht : L.linear (rationalPoints.map ((bc).map β.hom) a) =
      up G L.z * rationalPoints.map ((bc).map α.hom) (L.linear a) * (up G L.z)⁻¹ := by
    unfold linear
    rw [← comp_linear, L.twist, comp_linear, rationalExtend_eq_baseChangeBasePoint,
      adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
    rfl
  rw [geom_eq, geom_eq]
  change (L.linear a)⁻¹ * (L.linear p * up G L.z) * rationalPoints.map ((bc).map α.hom) (L.linear a) =
    L.linear (a⁻¹ * p * rationalPoints.map ((bc).map β.hom) a) * up G L.z
  rw [map_mul, map_mul, map_inv, ht]
  group

end Inclusion

variable [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {L : Inclusion α β} {R : Inclusion θ φ}
  {n : NormChart (geometricTwist β) (geometricTwist φ)}
  {N : NormChart (geometricTwist α) (geometricTwist θ)}

theorem Aligned.related (h : Aligned L R n N) {δ p} (hp : n.Related δ p) :
    N.Related (R.geometric δ) (L.geometric p) := by
  obtain ⟨s, r, x, y, u, hξ, hs, hr, he, he'⟩ := h
  obtain ⟨t, a, c, rfl, rfl⟩ := hp
  refine ⟨s t * u, x * L.linear a, y * R.linear c, ?_, ?_⟩
  · exact move L.geom_mul L.geom_conj hs he t a
  · rw [map_mul, ← hξ]
    exact move R.geom_mul R.geom_conj hr he' _ c

theorem Aligned.fiber (h : Aligned L R n N) {δ p} (hp : p ∈ normFiber n δ) :
    L.rational p ∈ normFiber N (R.rational δ) := by
  have q : n.Related (up J δ) (up M p) := by
    rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint]
    exact hp
  have k := h.related q
  rw [R.geom_extend, L.geom_extend, rationalExtend_eq_baseChangeBasePoint,
    rationalExtend_eq_baseChangeBasePoint] at k
  exact k

omit [IsAffineHom M.X.hom] in
private theorem galConj (σ : Ω ≃ₐ[F] Ω) (a p : rationalPoints (geometricGroup M)) :
    (rationalTwist (geometricTwist β)).conj (gal M σ a) (gal M σ p) =
      gal M σ ((rationalTwist (geometricTwist β)).conj a p) :=
  (StableRepresentatives.gal_conj β σ a p).symm

private theorem autoImage {n : NormChart β φ} (g : MulAut (rationalPoints M))
    (k : MulAut (rationalPoints J))
    (hg : ∀ a p, (rationalTwist β).conj (g a) (g p) = g ((rationalTwist β).conj a p))
    (hk : ∀ a p, (rationalTwist φ).conj (k a) (k p) = k ((rationalTwist φ).conj a p))
    (h : CarriesDiagram n n g k) (δ : rationalPoints J) :
    g '' classImage n δ = classImage n (k δ) := by
  obtain ⟨s, r, x, y, u, hξ, hs, hr, he, he'⟩ := h
  have h1 := move (i := (g).toMonoidHom) (j := g)
    (map_mul (g)) hg hs he
  have h2 := move (i := (k).toMonoidHom) (j := k)
    (map_mul (k)) hk hr he'
  ext p
  constructor
  · rintro ⟨q, ⟨t, a, c, ha, hc⟩, rfl⟩
    refine ⟨s t * u, x * g a, y * k c, (h1 t a).trans (congrArg g ha), ?_⟩
    rw [map_mul, ← hξ]
    exact (h2 _ c).trans (congrArg k hc)
  · rintro ⟨v, a, c, ha, hc⟩
    obtain ⟨t, ht⟩ := s.surjective (v * u⁻¹)
    obtain ⟨a', ha'⟩ := (g).surjective (x⁻¹ * a)
    obtain ⟨c', hc'⟩ := (k).surjective (y⁻¹ * c)
    refine ⟨_, ⟨t, a', c', rfl, (k).injective ?_⟩, ?_⟩
    · rw [← h2]
      change (rationalTwist (φ)).conj (y * k c') _ = _
      rw [hc', mul_inv_cancel_left, hξ, ← map_mul, ht, inv_mul_cancel_right]
      exact hc
    · rw [← h1]
      change (rationalTwist (β)).conj (x * g a') _ = _
      rw [ha', mul_inv_cancel_left, ht, inv_mul_cancel_right]
      exact ha

private theorem galImage (σ : Ω ≃ₐ[F] Ω) (h : CarriesDiagram n n (gal M σ) (gal J σ))
    (δ : rationalPoints (geometricGroup J)) :
    gal M σ '' classImage n δ = classImage n (gal J σ δ) := by
  exact autoImage _ _ (galConj (β := β) σ) (galConj (β := φ) σ) h δ

variable [CharZero F]

private theorem single {δ p} (hw : n.WeylCompatibility) (hp : n.Related δ p) :
    classImage n δ = Set.range (fun x => (rationalTwist (geometricTwist β)).conj x p) := by
  ext q
  constructor
  · exact fun hq => normClass _ _ _ _ n hw _ _ _ hp hq
  · rintro ⟨x, rfl⟩
    obtain ⟨t, a, c, ha, hc⟩ := hp
    exact ⟨t, a * x, c, by rw [TwistedSpace.conj_mul, ha], hc⟩

private theorem ambientGal (hw : N.WeylCompatibility) (h : Aligned L R n N)
    (σ : Ω ≃ₐ[F] Ω) (δ : rationalPoints (geometricGroup J))
    (he : gal M σ '' classImage n δ = classImage n (gal J σ δ))
    (hp : (classImage n δ).Nonempty) :
    gal G σ '' classImage N (R.geometric δ) = classImage N (gal H σ (R.geometric δ)) := by
  obtain ⟨p, hp⟩ := hp
  have hs : gal M σ p ∈ classImage n (gal J σ δ) := he ▸ Set.mem_image_of_mem _ hp
  rw [single hw (h.related hp), R.geom_gal, single hw (h.related hs), ← L.geom_gal]
  ext q
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨gal G σ a, galConj (β := α) σ _ _⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := (gal G σ).surjective a
    exact ⟨_, ⟨b, rfl⟩, (galConj (β := α) σ _ _).symm⟩

private theorem invClass (hw : n.WeylCompatibility) (hd : Descends n)
    {δ : rationalPoints J} {p} (hp : n.Related (up J δ) p) : InvariantClass β p := by
  intro σ
  have hs : gal M σ p ∈ classImage n (up J δ) := by
    have he := galImage σ (hd σ) (up J δ)
    rw [rationalConjugate_rationalExtend] at he
    rw [← he]
    exact ⟨p, hp, rfl⟩
  obtain ⟨a, ha⟩ := normClass _ _ _ _ n hw _ _ _ hp hs
  refine ⟨a, ?_⟩
  rw [ha]
  have he := baseChangeCoeffEquiv_rationalConjugate F Ω M σ p
  exact congrArg (fun x => x.left) he.symm

omit [CharZero F] [IsAffineHom M.X.hom] [IsAffineHom G.X.hom] in
theorem Inclusion.invariant (L : Inclusion α β) {p} (hp : InvariantClass β p) :
    InvariantClass α (L.geometric p) := by
  intro σ
  obtain ⟨a, ha⟩ := hp σ
  have he : gal M σ p = (rationalTwist (geometricTwist β)).conj a p := by
    apply (baseChangeCoeffEquiv F Ω M).injective
    rw [baseChangeCoeffEquiv_rationalConjugate]
    exact Over.OverMorphism.ext ha
  refine ⟨L.linear a, ?_⟩
  rw [L.geom_conj, ← he, ← L.geom_gal]
  have hx := baseChangeCoeffEquiv_rationalConjugate F Ω G σ (L.geometric p)
  exact congrArg (fun x => x.left) hx.symm

end LeviNorm

open LeviNorm

theorem leviNorm : LeviNormStatement.{u} := by
  intro F _ _ G M H J _ _ _ _ α β θ φ L R n N wn wN h
  refine ⟨fun _ _ hp => ⟨h.related hp, single wN (h.related hp)⟩, ?_, ?_,
    fun _ _ hp => h.fiber hp, fun _ _ hp hs => ⟨h.fiber hp.1, hs⟩⟩
  · intro σ
    refine ⟨L.geom_gal σ, R.geom_gal σ, fun hc δ => ?_⟩
    have he := galImage σ hc δ
    exact ⟨he, ambientGal wN h σ δ he⟩
  · intro hd δ p hp
    have hi := invClass wn hd (δ := δ) (p := p) (by rw [rationalExtend_eq_baseChangeBasePoint]; exact hp)
    exact ⟨hi, L.invariant hi⟩

end Langlands.Endoscopy.MW
