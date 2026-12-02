import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Jacquet.Coinvariants
import Langlands.Representation.Twist.RealPower
import Langlands.Representation.Shahidi.TwoBlocks
import Langlands.JacquetLanglands.EssentiallySquareIntegrable

/-! # Ingredients for products of two cuspidal genuine representations

Three notions used by Kaplan, Lapid and Zou, Proposition 6.10: the twist `π ↦ π ν ^ s` by a real
power of `ν = |det ∘ p|`, for a group `G` with a coefficient map `ι` and a continuous homomorphism
`p : G →* GL_r(F)` trivial on the coefficients; quasicuspidality of a representation of a whole
cover of `GL_r(F)` (the coinvariants of the lifted radical of every proper standard parabolic
vanish); and the family over the two blocks of `Shahidi.twoBlocks r₁ r₂` built from one element
of each slot. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uA uG uV uW uF uT

section RealPower

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Type uA} [CommGroup A] {G : Type uG} [Group G] {r : ℕ}
  (ι : A →* G) (p : G →* GeneralLinear r F)

/-- The character `g ↦ |det (p g)| ^ s` of `G`, for the residue-normalized absolute value of `F`
(the character `ν ^ s` of Kaplan, Lapid and Zou, with `ν = |det| ∘ p`). -/
def kpRealPowerCharacter (s : ℝ) : G →* ℂˣ :=
  (realPowerCharacter (JacquetLanglands.determinantNorm F r) s).comp p

@[simp]
theorem coe_kpRealPowerCharacter (s : ℝ) (g : G) :
    (kpRealPowerCharacter p s g : ℂ) =
      (((LocalField.residueNormalizedAbsoluteValue F (GeneralLinear.determinant (p g) : F)) ^ s :
        ℝ) : ℂ) := rfl

/-- The character is trivial on the coefficients when `p` is. -/
theorem kpRealPowerCharacter_coefficient (hpι : ∀ a, p (ι a) = 1) (s : ℝ) (a : A) :
    kpRealPowerCharacter p s (ι a) = 1 := by
  rw [kpRealPowerCharacter, MonoidHom.comp_apply, hpι, map_one]

variable [TopologicalSpace G]

/-- If `p` is continuous, the kernel of `ν ^ s` is open: it is the inverse image under `p` of the
kernel of `|det| ^ s` on `GL_r(F)`, which contains the open kernel of `|det|`. -/
theorem isOpen_ker_kpRealPowerCharacter (hp : Continuous p) (s : ℝ) :
    IsOpen ((kpRealPowerCharacter p s).ker : Set G) := by
  have hK : IsOpen ((realPowerCharacter (JacquetLanglands.determinantNorm F r) s).ker :
      Set (GeneralLinear r F)) :=
    isOpen_ker_realPowerCharacter _ (JacquetLanglands.isOpen_determinantNorm_ker F r) s
  exact hK.preimage hp

variable (hp : Continuous p) (hpι : ∀ a, p (ι a) = 1) (ε : FaithfulCoefficientCharacter A)

/-- The twist `π ↦ π ν ^ s` of a genuine smooth representation, for `ν = |det| ∘ p` and a real
number `s`. -/
def kpRealPowerTwist (s : ℝ) :
    GenuineSmoothRep.{uA, uG, uV} ι ε ⥤ GenuineSmoothRep.{uA, uG, uV} ι ε :=
  GenuineSmoothRep.twistFunctor ι ε (kpRealPowerCharacter p s)
    (isOpen_ker_kpRealPowerCharacter p hp s) (kpRealPowerCharacter_coefficient ι p hpι s)

@[simp]
theorem kpRealPowerTwist_obj_representation (s : ℝ) (π : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    ((kpRealPowerTwist ι p hp hpι ε s).obj π).obj.representation =
      Langlands.twist (kpRealPowerCharacter p s) π.obj.representation := rfl

end RealPower

section Quasicuspidal

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Quasicuspidality on the whole cover: for every proper standard parabolic of `GL_r(F)`, the
coinvariants of the lifted unipotent radical vanish. Neither smoothness nor admissibility is part
of this predicate. -/
def IsKPQuasicuspidal {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) : Prop :=
  ∀ C : BlockShape r, C.parabolic F ≠ ⊤ →
    Subsingleton (Jacquet.Coinvariants ρ
      (@ClosedSemidirect.Triple.U σ.Extension _ D.topology (kpParabolicTriple σ D hn C)))

/-- Quasicuspidality is invariant under an intertwining equivalence. -/
theorem isKPQuasicuspidal_iff_of_equiv {V : Type uV} {W : Type uW}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ σ.Extension V} {ρ' : Representation ℂ σ.Extension W}
    (e : ρ.Equiv ρ') :
    IsKPQuasicuspidal σ D hn ρ ↔ IsKPQuasicuspidal σ D hn ρ' :=
  forall_congr' fun _ => imp_congr_right fun _ => Jacquet.coinvariants_subsingleton_iff e _

end Quasicuspidal

section TwoBlocks

/-- The family over the two blocks of `Shahidi.twoBlocks r₁ r₂` whose first entry is `x₁` and
whose second entry is `x₂`, for a family of types `T` indexed by the block size. -/
def twoBlocksFamily {T : ℕ → Sort uT} {r₁ r₂ : ℕ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (x₁ : T r₁)
    (x₂ : T r₂) :
    ∀ i : Fin (Shahidi.twoBlocks r₁ r₂ h₁ h₂).length, T ((Shahidi.twoBlocks r₁ r₂ h₁ h₂).size i) :=
  Fin.cons x₁ (Fin.cons x₂ finZeroElim)

@[simp]
theorem twoBlocksFamily_zero {T : ℕ → Sort uT} {r₁ r₂ : ℕ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (x₁ : T r₁) (x₂ : T r₂) : twoBlocksFamily h₁ h₂ x₁ x₂ 0 = x₁ := rfl

@[simp]
theorem twoBlocksFamily_one {T : ℕ → Sort uT} {r₁ r₂ : ℕ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (x₁ : T r₁) (x₂ : T r₂) : twoBlocksFamily h₁ h₂ x₁ x₂ 1 = x₂ := rfl

end TwoBlocks

end Langlands.KazhdanPatterson
