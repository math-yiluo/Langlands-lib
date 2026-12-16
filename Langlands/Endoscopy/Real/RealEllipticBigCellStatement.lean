import Langlands.Endoscopy.Real.RealEllipticKostantStatement
import Langlands.Group.RootPairingCoxeterProof
import Langlands.GroupScheme.Absolute.BruhatCoveringStatement

/-! # Bruhat position of a diagonalizer for a negative Kostant section -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Real

open EllipticKostant IsAddIndecomposable

namespace EllipticBigCell

variable {G L I R M N : Type*} [Group G] [MulAction G L]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing I R M N} [Finite I] [P.IsCrystallographic] {f : Module.Dual R M}

/-- Opposite Bruhat decomposition with unipotent factors. -/
def OppositeCover (U D V : Subgroup G) : Prop :=
  ∀ g : G, ∃ u ∈ U, ∃ d : D, ∃ v ∈ V, g = u * d.val * v

/-- The index `i` belongs to `support x` when the component at the root
`-P.root i` of `x` is nonzero. The map `weyl` is defined on the normalizer. -/
structure RootSupport (P : RootPairing I R M N) (f : Module.Dual R M)
    (U D V : Subgroup G) (H Z : L) where
  support : L → Set I
  weyl : D →* P.weylGroup
  chamber (i : I) : f (P.root i) ≠ 0
  upper (u : G) : u ∈ U → baseOf P.root (f : M →+ R) ⊆ support (u • Z)
  lower (v : G) : v ∈ V → ∀ i ∈ support (v • H), 0 < f (P.root i)
  transport (d : D) (x : L) (i : I) : i ∈ support (d.val • x) →
    P.weylGroupToPerm (weyl d)⁻¹ i ∈ support x
  toral (d : D) : weyl d = 1 → d.val • H = H
  normalizes (d : D) : weyl d = 1 → ∀ v ∈ V, d.val * v * d.val⁻¹ ∈ V

variable {U D V : Subgroup G} {H Z : L}

theorem RootSupport.position (q : RootSupport P f U D V H Z) {u v : G} {d : D}
    (hu : u ∈ U) (hv : v ∈ V) (h : (u * d.val * v) • H = Z) : q.weyl d = 1 := by
  obtain ⟨_,_,cs,_,_,hlen⟩ :=
    Langlands.Group.rootPairingWeylCoxeterStatement_proof I R M N P f q.chamber
  have he : d.val • (v • H) = u⁻¹ • Z := by
    rw [← h, mul_smul, mul_smul, inv_smul_smul]
  by_contra hne
  obtain ⟨i,hi⟩ := cs.exists_rightDescent_of_ne_one (inv_ne_one.mpr hne)
  have hs : i.val ∈ q.support (d.val • (v • H)) := by
    rw [he]
    exact q.upper _ (U.inv_mem hu) i.property
  apply (not_lt_of_gt hi)
  rw [hlen, P.weylGroup_apply_root]
  exact q.lower _ hv _ (q.transport d _ _ hs)

theorem RootSupport.normalize (q : RootSupport P f U D V H Z)
    (cover : OppositeCover U D V) {g : G} (h : g • H = Z) :
    ∃ a : G, Normalized U V a ∧ a • H = Z ∧ ∃ d : D, q.weyl d = 1 ∧ g = a * d.val := by
  obtain ⟨u,hu,d,v,hv,rfl⟩ := cover g
  have hw := q.position (d := d) hu hv h
  refine ⟨u * (d.val * v * d.val⁻¹), ⟨u,hu,_,q.normalizes d hw v hv,rfl⟩,
    ?_, d, hw, by group⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr (q.toral d hw).symm, ← mul_smul, ← mul_assoc, h]

/-- Remove an ambient conjugation before normalizing. -/
theorem RootSupport.of_conjugate (q : RootSupport P f U D V H Z)
    (cover : OppositeCover U D V) {k h : G} (he : h • H = k • Z) :
    ∃ g : G, Normalized U V g ∧ g • H = Z := by
  obtain ⟨g,hg,hg',_⟩ := q.normalize cover (g := k⁻¹ * h) (by rw [mul_smul, he, inv_smul_smul])
  exact ⟨g,hg,hg'⟩

/-- A symmetry preserving both radicals and the two Lie elements fixes
the normalized diagonalizer, even when the original one was not fixed. -/
theorem RootSupport.fixed (q : RootSupport P f U D V H Z)
    (cover : OppositeCover U D V) {k h : G} (he : h • H = k • Z)
    (T : Subgroup G) (ho : U ⊓ (V ⊔ T) = ⊥) (ht : V ⊓ T = ⊥)
    (hreg : ∀ g : G, g • H = H → g ∈ T)
    (A : MulAut G) (F : L → L) (hA : ∀ (g : G) (x : L), F (g • x) = A g • F x)
    (hU : ∀ u ∈ U, A u ∈ U) (hV : ∀ v ∈ V, A v ∈ V)
    (hH : F H = H) (hZ : F Z = Z) :
    ∃ g : G, Normalized U V g ∧ g • H = Z ∧ A g = g := by
  obtain ⟨g,hg,hg'⟩ := q.of_conjugate cover he
  refine ⟨g,hg,hg',?_⟩
  have hn : Normalized U V (A g) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := hg
    exact ⟨_,hU u hu,_,hV v hv,map_mul _ _ _⟩
  have hAg : A g • H = Z := by
    simpa only [hA, hH, hZ] using congrArg F hg'
  apply Normalized.unique ho ht hn hg
  apply hreg
  rw [mul_smul,hg',← hAg,inv_smul_smul]

universe u

abbrev Points {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X

/-- Factorization of Borel points by a positive radical and a normalizer,
with a normalizer representative carrying this radical to the negative one. -/
structure Radicals {k : Type u} [Field k]
    {G B : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (b : B ⟶ G) (t : T.toGrp ⟶ G) (U V : Subgroup (Points G)) : Prop where
  factor (x : Points B) : ∃ u ∈ U, ∃ d : normalizerPoints t, x ≫ b.hom.hom = u * d.val
  longest : ∃ w : normalizerPoints t, ∀ u ∈ U, w.val⁻¹ * u * w.val ∈ V

end EllipticBigCell

open EllipticBigCell

universe u

/-- Obtain the opposite cover over an algebraically closed field from a Borel pair. -/
def RealEllipticBigCellStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G B : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (b : B ⟶ G) (t : T.toGrp ⟶ G), IsConnectedReductive G → IsBorelPair b t →
    ∀ (U V : Subgroup (Points G)), Radicals b t U V → OppositeCover U (normalizerPoints t) V

namespace EllipticBigCell

open EllipticSplitting

variable {k : Type u} [Field k] [IsAlgClosed k]
    {G B : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {b : B ⟶ G} {t : T.toGrp ⟶ G} {U V : Subgroup (Points G)}
    {L I R M N X : Type*} [MulAction (Points G) L] [CommGroup X]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing I R M N} [Finite I] [P.IsCrystallographic] {f : Module.Dual R M}
    {n : ℕ} {φ : Fin n → SL →* Points G} {H : Fin (n+1) → L} {Z : L}
    {a c : Fin n → ℂˣ} {chart : Point X →* Points G} {l : Fin n → X →* Multiplicative ℤ}
    {S : MulAut (Points G)} {τ : L → L}

/-- The normalizer cocycle from a diagonalizer of a conjugate, without
an initial big cell assumption. -/
theorem normalized_cocycle (hc : RealEllipticBigCellStatement.{u})
    (hG : IsConnectedReductive G) (hb : IsBorelPair b t) (hd : Radicals b t U V)
    (q : RootSupport P f U (normalizerPoints t) V (H 0) Z)
    (d : Coordinates U V φ H Z a c) (hl : Coroots chart φ l) (hr : Rational chart U V H Z S τ)
    {r h : Points G} (he : h • H 0 = r • Z) :
    ∃ g : Points G, Normalized U V g ∧ g • H 0 = Z ∧
      g⁻¹ * S g = chart (correction l (c * a)) * representative φ (Fin.last n) := by
  obtain ⟨g,hg,hg'⟩ := q.of_conjugate (hc b t hG hb U V hd) he
  exact ⟨g,hg,hg',cocycle d hl hr g hg hg'⟩

end EllipticBigCell

end Langlands.Endoscopy.Real
