import Langlands.Endoscopy.Weighted.HyperspecialClassSupport
import Langlands.Endoscopy.Weighted.TransportedTwistProof
import Langlands.Endoscopy.Weighted.TwistedJordanProof
import Langlands.Endoscopy.Weighted.JordanSupportProof
import Langlands.Endoscopy.Weighted.LeviUnitClassesProof
import Langlands.Endoscopy.TwistedSpaceChart

/-! # Proof of support on the twists meeting the intersected hyperspecial coset -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

open GroupScheme GaloisPointComparison CharZeroLocalField

universe u v w t e l a b

namespace HyperspecialClassSupport

section Points

variable {G : Type u} {X : Type v} [Group G] {B : TwistedSpace G X}

/-- The left coordinate at the origin of a coset is unique. -/
theorem left_mem_twistedCoset_iff (K : Subgroup G) (o : X) (g : G) :
    B.left g o ∈ twistedCoset B K o ↔ g ∈ K := by
  constructor
  · rintro ⟨k, hk, he⟩
    rwa [(B.left_bijective o).injective he] at hk
  · exact fun hg => ⟨g, hg, rfl⟩

variable {H : Type w} [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {i : G →* H} {k : X → H}

/-- Commuting a realized point past the image of `G` applies its twist. -/
theorem realization_comm (r : TwistedRealization B i k) (δ : X) (g : G) :
    k δ * i g = i (B.ad δ g) * k δ := by
  rw [← r.right, B.right_eq_left_ad, r.left]

/-- If the twist of `δ` preserves `K`, then the powers of a realized `K`-translate
of `δ` differ from those of `δ` by the image of an element of `K`. -/
theorem pow_left (r : TwistedRealization B i k) (K : Subgroup G) {δ : X}
    (hK : ∀ g ∈ K, B.ad δ g ∈ K) {c : G} (hc : c ∈ K) (n : ℕ) :
    ∃ d ∈ K, k (B.left c δ) ^ n = i d * k δ ^ n := by
  induction n with
  | zero => exact ⟨1, K.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨c * B.ad δ d, K.mul_mem hc (hK d hd), ?_⟩
    rw [pow_succ', he, r.left, mul_assoc, ← mul_assoc (k δ), realization_comm r, map_mul,
      pow_succ']
    simp only [mul_assoc]

end Points

section Ordinary

variable {A : SimultaneousTransfer.Tests.{u,v}} (R : Ordinary A)

/-- The twist of the chosen point preserves `K`. -/
theorem ad_point_mem {g : R.G} (hg : g ∈ R.measure.K) : R.space.ad R.point g ∈ R.measure.K := by
  rw [← R.normalizes]
  exact Subgroup.mem_map_of_mem _ hg

/-- The twist of every member of the hyperspecial coset preserves `K`. -/
theorem ad_mem {δ : R.X} (hδ : δ ∈ R.coset) {g : R.G} (hg : g ∈ R.measure.K) :
    R.space.ad δ g ∈ R.measure.K := by
  obtain ⟨c, hc, rfl⟩ := hδ
  change R.space.ad (R.space.left c R.point) g ∈ _
  rw [R.space.ad_left, MulEquiv.trans_apply, MulAut.conj_apply]
  exact R.measure.K.mul_mem (R.measure.K.mul_mem hc (ad_point_mem R hg)) (R.measure.K.inv_mem hc)

/-- Right translation of the chosen point by `K` stays in the hyperspecial coset. -/
theorem right_point_subset :
    R.space.right R.point '' (R.measure.K : Set R.G) ⊆
      twistedCoset R.space R.measure.K R.point := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, ad_point_mem R hg, (R.space.right_eq_left_ad _ _).symm⟩

variable {H : Type b} [Group H] [TopologicalSpace H] {i : R.G →* H} {k : R.X → H}

/-- A prime-to-`p` power condition at one member of the hyperspecial coset holds at
every member. -/
theorem power_of_exists (r : TwistedRealization R.space i k) {p : ℕ}
    (h : ∃ δ ∈ R.coset, HasPrimeToPowerIn p (k δ) (R.measure.K.map i)) :
    ∀ δ ∈ R.coset, HasPrimeToPowerIn p (k δ) (R.measure.K.map i) := by
  obtain ⟨δ₀, hδ₀, n, hn, hpn, hk⟩ := h
  intro δ hδ
  obtain ⟨c, hc, rfl⟩ := hδ
  obtain ⟨c₀, hc₀, he₀⟩ := hδ₀
  have hδ' : R.space.chart R.point c = R.space.left (c * c₀⁻¹) δ₀ := by
    rw [← he₀]
    change R.space.left c R.point = R.space.left (c * c₀⁻¹) (R.space.left c₀ R.point)
    rw [← R.space.mul_left, inv_mul_cancel_right]
  obtain ⟨d, hd, he⟩ := pow_left r R.measure.K (fun g hg => ad_mem R ⟨c₀, hc₀, he₀⟩ hg)
    (R.measure.K.mul_mem hc (R.measure.K.inv_mem hc₀)) n
  obtain ⟨d', hd', hk'⟩ := hk
  refine ⟨n, hn, hpn, ?_⟩
  rw [hδ', he, ← hk', ← map_mul]
  exact Subgroup.mem_map_of_mem _ (R.measure.K.mul_mem hd hd')

/-- If a conjugate of `δ` lies in the hyperspecial coset, so does the same conjugate
of the prime-to-`p` factor of `δ`. -/
theorem conj_mem_coset_of_jordan [IsTopologicalGroup H] [T2Space H] {p : ℕ} (hp : p.Prime)
    (r : TwistedRealization R.space i k)
    (power : ∀ δ ∈ R.coset, HasPrimeToPowerIn p (k δ) (R.measure.K.map i))
    {δ ζ : R.X} {u : R.G} (hJ : IsTwistedJordan p R.space k δ ζ u) (g : R.G)
    (hg : R.space.conj g δ ∈ R.coset) : R.space.conj g ζ ∈ R.coset := by
  let U : TwistedUnit R.space :=
    { K := R.measure.K
      isOpen := R.measure.isOpen
      isCompact := R.measure.isCompact
      origin := R.point
      normalizes := by
        apply Set.Subset.antisymm
        · rintro _ ⟨g, hg, rfl⟩
          have hg' : g ∈ R.measure.K.map (R.space.ad R.point).toMonoidHom := by
            rw [R.normalizes]
            exact hg
          obtain ⟨g', hg', rfl⟩ := hg'
          exact ⟨g', hg', R.space.right_eq_left_ad _ _⟩
        · exact right_point_subset R }
  have htest (z : R.X) : U.test R.space z ≠ 0 ↔ z ∈ R.coset := by
    change ((fun g => R.space.left g R.point) '' (R.measure.K : Set R.G)).indicator
      (fun _ => (1 : ℂ)) z ≠ 0 ↔
        z ∈ ((fun g => R.space.left g R.point) '' (R.measure.K : Set R.G))
    by_cases hz : z ∈ ((fun g => R.space.left g R.point) '' (R.measure.K : Set R.G))
    · simp [hz]
    · simp [hz]
  have hJg := ((twistedJordan p hp R.space i k r).2 δ ζ u hJ).2.1 g
  have hx := (jordanSupport p hp.pos R.space U i k r _ _ _ hJg).1 ((htest _).mpr hg) (power _ hg)
  exact (htest _).mp hx.2

end Ordinary

section Rational

variable {F : Type t} [Field F]

/-- `twistRationalMap` is natural for morphisms of group schemes. -/
theorem twistRationalMap_natural {G G' : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ G') (x : rationalPoints G) :
    twistRationalMap F G' (rationalPoints.map f x) =
      G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) (twistRationalMap F G x) := by
  change GaloisPoint.extend F (SeparableClosure F) G'
    (rationalCoeffEquiv F G' (rationalPoints.map f x)) = _
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (Algebra.ofId F (SeparableClosure F)))) _

/-- Rational points are fixed by the absolute Galois group. -/
theorem twistRationalMap_mem_fixedGroup {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : rationalPoints G) :
    twistRationalMap F G x ∈
      TwistedConjugacy.fixedGroup (SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :=
  fun σ => GaloisPoint.conjugate_extend F (SeparableClosure F) G σ _

end Rational

section Levi

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type a} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {P : InducedRegular.{u,v,w,t,e,l} F} {T : HyperspecialTwistData M B}

/-- The origin lies in the rational coset. -/
theorem origin_mem : T.origin ∈ twistedCoset B (twistRationalMap F G).range T.origin :=
  ⟨1, Subgroup.one_mem _, B.one_left _⟩

/-- Left translation by rational points preserves the rational coset. -/
theorem left_mem {x : X} (hx : x ∈ twistedCoset B (twistRationalMap F G).range T.origin)
    (g : rationalPoints G) :
    B.left (twistRationalMap F G g) x ∈ twistedCoset B (twistRationalMap F G).range T.origin := by
  obtain ⟨_, ⟨h, rfl⟩, rfl⟩ := hx
  refine ⟨_, ⟨g * h, rfl⟩, ?_⟩
  change B.left (twistRationalMap F G (g * h)) T.origin = _
  rw [map_mul, B.mul_left]

/-- Right translation by rational points preserves the rational coset, because the
twist of the origin comes from an automorphism of `G`. -/
theorem right_mem {x : X} (hx : x ∈ twistedCoset B (twistRationalMap F G).range T.origin)
    (g : rationalPoints G) :
    B.right x (twistRationalMap F G g) ∈ twistedCoset B (twistRationalMap F G).range T.origin := by
  obtain ⟨_, ⟨h, rfl⟩, rfl⟩ := hx
  have hnat : B.ad T.origin (twistRationalMap F G g) =
      twistRationalMap F G (rationalPoints.map T.β.asIso.hom g) := by
    rw [twistRationalMap_natural]
    exact DFunLike.congr_fun T.originAction _
  refine ⟨_, ⟨h * rationalPoints.map T.β.asIso.hom g, rfl⟩, ?_⟩
  change B.left (twistRationalMap F G (h * _)) T.origin =
    B.right (B.left (twistRationalMap F G h) T.origin) (twistRationalMap F G g)
  rw [B.commute, B.right_eq_left_ad, hnat, map_mul, B.mul_left]

variable (L : RationalLevi P T)

/-- The chart sends rational translates of the origin to translates of the chosen point. -/
theorem point_left (g : rationalPoints G) :
    L.point (B.left (twistRationalMap F G g) T.origin) = P.R.space.left (L.f g) P.R.point := by
  rw [L.left g _ origin_mem, L.origin]

/-- The image of the rational coset is the Levi coset. -/
theorem image_point : L.point '' twistedCoset B (twistRationalMap F G).range T.origin =
    twistedCoset P.R.space P.M P.R.point := by
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩
    refine ⟨L.f g, ?_, (point_left L g).symm⟩
    rw [← L.image]
    exact ⟨g, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    rw [← L.image] at hm
    obtain ⟨g, rfl⟩ := hm
    exact ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, point_left L g⟩

/-- On the rational coset, the hyperspecial coset detects the twisted unit. -/
theorem point_mem_coset_iff {x : X}
    (hx : x ∈ twistedCoset B (twistRationalMap F G).range T.origin) :
    L.point x ∈ P.R.coset ↔ x ∈ T.unit := by
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hx
  change L.point (B.left (twistRationalMap F G g) T.origin) ∈
    twistedCoset P.R.space P.R.measure.K P.R.point ↔ _
  rw [point_left, left_mem_twistedCoset_iff]
  constructor
  · intro hg
    refine ⟨twistRationalMap F G g, ⟨g, ?_, rfl⟩, rfl⟩
    rw [L.intersection]
    exact hg
  · rintro ⟨_, ⟨g', hg', rfl⟩, he⟩
    have h1 := congrArg L.point he
    change L.point (B.left (twistRationalMap F G g') T.origin) =
      L.point (B.left (twistRationalMap F G g) T.origin) at h1
    rw [point_left, point_left] at h1
    rw [← (P.R.space.left_bijective _).injective h1]
    rw [L.intersection] at hg'
    exact hg'

/-- Rational conjugation preserves the rational coset, and the chart intertwines it with
conjugation by the image in the ambient group. -/
theorem conj_mem_and_point {x : X}
    (hx : x ∈ twistedCoset B (twistRationalMap F G).range T.origin) (g : rationalPoints G) :
    B.conj (twistRationalMap F G g) x ∈ twistedCoset B (twistRationalMap F G).range T.origin ∧
      L.point (B.conj (twistRationalMap F G g) x) = P.R.space.conj (L.f g) (L.point x) := by
  have h1 : B.left (twistRationalMap F G g)⁻¹ x ∈
      twistedCoset B (twistRationalMap F G).range T.origin := by
    rw [← map_inv]
    exact left_mem hx g⁻¹
  refine ⟨right_mem h1 g, ?_⟩
  rw [TwistedSpace.conj, L.right g _ h1, ← map_inv, L.left _ _ hx, TwistedSpace.conj, map_inv]

end Levi

end HyperspecialClassSupport

open HyperspecialClassSupport

/-- Coset image, unit detection and equivariance follow from the fields of the rational
Levi chart; the survival criterion combines Jordan transport and extraction in the unit
with the Levi projection of W4 §5.4 (1). -/
theorem hyperspecialClassSupport : HyperspecialClassSupportStatement.{u,v,w,t,e,l,a,b} := by
  intro F _ _ _ _ _ P G hG M hM hb Γ A j X B T L C
  refine ⟨image_point L, fun x hx => point_mem_coset_iff L hx,
    fun x hx g => conj_mem_and_point L hx g, ?_⟩
  intro H _ _ _ _ i k ⟨pos⟩
  have power := power_of_exists P.R pos.realization pos.power
  refine ⟨power, ?_⟩
  intro y hy δ u hJ hδ
  obtain ⟨hξC, -⟩ := transportedTwist F G hG M hM hb T y hy
  have hηM : L.point (B.conj y⁻¹ T.base) ∈ twistedCoset P.R.space P.M P.R.point := by
    rw [← image_point L]
    exact ⟨_, hξC, rfl⟩
  -- The Levi projection, with the Jordan extraction as its hypothesis on conjugates.
  obtain ⟨m, hm, hmK⟩ := leviUnitClassStatement_holds P.R.space P.R.measure.K pos.U P.M
    P.R.point (right_point_subset P.R) pos.stableU pos.stableM pos.normalizes pos.iwasawa
    pos.projection δ _ hηM
    (conj_mem_coset_of_jordan P.R (residueChar_prime F) pos.realization power hJ) hδ
  rw [← L.image] at hm
  obtain ⟨g₀, rfl⟩ := hm
  obtain ⟨hC', heq⟩ := conj_mem_and_point L hξC g₀
  have hunit : B.conj (j g₀) (B.conj y⁻¹ T.base) ∈ T.unit := by
    rw [← point_mem_coset_iff L hC', heq]
    obtain ⟨c, hc, he⟩ := hmK
    exact ⟨c, hc.1, he⟩
  refine ⟨j g₀⁻¹, ⟨Subgroup.mem_top _, twistRationalMap_mem_fixedGroup _⟩, ?_⟩
  rw [← B.conj_mul] at hunit
  have hinv : (j g₀⁻¹ * y)⁻¹ = y⁻¹ * j g₀ := by
    rw [mul_inv_rev, map_inv, inv_inv]
  rw [hinv]
  exact hunit

end Langlands.Endoscopy.Weighted.Unramified
