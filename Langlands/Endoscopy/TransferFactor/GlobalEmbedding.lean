import Langlands.Endoscopy.TransferFactor.AdelicFactor
import Langlands.Endoscopy.TransferFactor.GlobalRoots
import Langlands.Endoscopy.TransferFactor.RelativeStatements
import Langlands.Endoscopy.Data.Localization

/-! # Rational admissible embeddings and adelic images in LS §6.3 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe v w

variable (F : Type) [Field F] [NumberField F]
    (G₀ H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    (W : Type v) [Group W] [TopologicalSpace W]
    (Wv : Places F → Type w) [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]

local notation "K" => AlgebraicClosure F

/-- An ordinary global datum in a matrix realization with its Weil maps, pinned
quasi-split groups and identification of the dual tori. -/
structure TransferData where
  L : MatrixLGroup W
  loc : ∀ v, Wv v →ₜ* W
  D : GlobalStandardEndoscopicDatum L loc
  q : W →* Gal(AlgebraicClosure F/F)
  continuous : Continuous q
  dense : DenseRange q
  quasiSplit : IsQuasiSplit G₀
  quasiSplitH : IsQuasiSplit H
  dG : GaloisPinningData F K G₀
  dH : GaloisPinningData F K H
  jG : PinnedDualTorus dG →* ComplexGL L.n
  jH : PinnedDualTorus dH →* ComplexGL L.n
  ℓ : cocharacterLattice dH.toSplitPinning.torus ≃+ cocharacterLattice dG.toSplitPinning.torus
  dualG : ∃ (x : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n) (s₀ : W → ComplexGL L.n),
    IsLGroupSplitting L.group dG q jG x s₀
  dualH : ∃ x : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n,
    IsEndoscopicGroup D.datum dH q jH x
  compatible : IsCompatibleDualTori dG dH jG jH ℓ.toAddMonoidHom

variable {F G₀ H W Wv} {G : GroupScheme (Spec (CommRingCat.of F))} (p : LiftedTwist F G G₀)
    (E : TransferData F G₀ H W Wv)

/-- A point of `H(F)` and an admissible embedding of its torus over `F`. -/
structure TorusImage (γH : Lie.AffinePoints H F) where
  a : Maximal F G₀
  b : Maximal F H
  f : b.T ≅ a.T
  admissible : IsAdmissibleEmbedding E.dG E.dH E.ℓ.toAddMonoidHom a.i b.i f.hom
  t : Lie.AffinePoints b.T.toGrp F
  point : b.point t = γH

variable {E} {γH : Lie.AffinePoints H F} (c : TorusImage E γH)

/-- The image of the rational point in the torus of the quasi-split group. -/
def TorusImage.image : Lie.AffinePoints c.a.T.toGrp F :=
  GroupScheme.affinePointsTarget c.b.T.toGrp (CommGroupScheme.groupHom c.f.hom)
    (CommAlgCat.of F F) c.t

/-- Strong regularity is tested on the full geometric centralizer. -/
def TorusImage.Strong : Prop :=
  IsStronglyRegularPoint F K γH ∧ IsStronglyRegularPoint F K (c.a.point c.image)

/-- The dual embedding comes from an identification of the pinned torus of `H`
with the given torus by conjugation, followed by `f`. -/
def TorusImage.IsDual (e : DualTorusEmbedding E.D.datum (cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.a.T))) : Prop :=
  ∃ (hH : Lie.AffinePoints H K) (eH : E.dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.b.T),
    IsConjugatingIso E.dH c.b.i hH eH ∧ IsAdmissibleDualEmbedding E.dH E.jH eH c.f.hom e

variable (E) (γH) (δ : AdelicGroupPoints F G)

/-- LS §6.3, on the strongly `G`-regular locus. -/
def IsAdelicImage : Prop :=
  ∃ c : TorusImage E γH, c.Strong ∧ IsAdelicImageAt p c.a c.image δ

/-- The graph of the single-pair value, allowing all rational admissible embeddings. -/
def HasDValue (d : ℂˣ) : Prop :=
  ∃ (c : TorusImage E γH) (e : DualTorusEmbedding E.D.datum ((p.choice c.a).lattice K)),
    c.Strong ∧ c.IsDual e ∧ HasDValueAt p c.a c.image δ e.sT d

theorem HasDValue.image {d : ℂˣ} (h : HasDValue p E γH δ d) : IsAdelicImage p E γH δ := by
  obtain ⟨c, _, hs, _, _, _, ⟨g, _, _, hg, _⟩, _⟩ := h
  exact ⟨c, hs, g, hg⟩

end Langlands.Endoscopy.TransferFactor.Global
