import Langlands.Stabilization.Local.OrbitalExtension

/-! # Changing lattice coordinates on the Levi height torsor -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart

universe u v w r t s

variable {M : Type u} [Group M] [TopologicalSpace M]
  {B : Type v} [AddCommGroup B] {L : Type w} [AddCommGroup L]
  (D : HeightChart M B) (e : B ≃+ L)

/-- Express the height in coordinates `e`, translating the new origin by `a`. -/
def heightCoordinates (a : L) : HeightChart M L where
  linear := e.toAddMonoidHom.comp D.linear
  origin := a + e D.origin
  loc := D.loc.comp e

private theorem heightCoordinates_height (a : L) (g : M) :
    (heightCoordinates D e a).height g = a + e (D.height g) := by
  simp [heightCoordinates, height, add_assoc]

variable {D} {ι : Type r} (O : OrbitalChart D ι)

/-- The Haar frame and compact orbital forms remain fixed under the affine change. -/
def orbitalCoordinates (a : L) : OrbitalChart (heightCoordinates D e a) ι where
  haar := O.haar
  ht j := a + e (O.ht j)
  value := O.value
  atHeight j b f := by
    have h : (heightCoordinates D e a).compactCut b f =
        D.compactCut (fun y => b (a + e y)) f := by
      apply Subtype.ext
      funext g
      change b ((heightCoordinates D e a).height g) * f g = b (a + e (D.height g)) * f g
      rw [heightCoordinates_height]
    rw [h]
    exact O.atHeight j _ f

private theorem cut_coordinates (a : L) (y : B) (f : M → ℂ) :
    D.cut (point y) f = (heightCoordinates D e a).cut (point (a + e y)) f := by
  funext g
  change point y (D.height g) * f g =
    point (a + e y) ((heightCoordinates D e a).height g) * f g
  simp [heightCoordinates_height, point]

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
  [TotallyDisconnectedSpace M]

/-- Read a test in the original chart without changing its underlying function. -/
def restoreTest (D : HeightChart M B) (a : L) :
    (heightCoordinates D e a).ac →ₗ[ℂ] D.ac where
  toFun f := ⟨f.val, f.property.1, fun y => by
    rw [cut_coordinates e a y f.val]
    exact f.property.2 _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Return an invariant class computed in lattice coordinates to the initial quotient. -/
def restoreClass (a : L) : (orbitalCoordinates e O a).almost.Q →ₗ[ℂ] O.almost.Q :=
  (orbitalCoordinates e O a).almost.kernel.mapQ O.almost.kernel (restoreTest e D a) (by
    intro f hf
    rw [Tests.kernel, Submodule.mem_iInf] at hf
    erw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
    intro j
    change O.value j (D.slice (O.ht j) (restoreTest e D a f)) = 0
    have h : D.slice (O.ht j) (restoreTest e D a f) =
        (heightCoordinates D e a).slice (a + e (O.ht j)) f :=
      Subtype.ext (cut_coordinates e a _ f.val)
    rw [h]
    exact hf j)

/-- Restriction of an almost compact map in lattice coordinates to compact inputs,
with values in the original Levi quotient. -/
def onCompact {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {A : Type s} [AddCommGroup A] (a : L) (C : HeightChart G A)
    (Φ : C.ac →ₗ[ℂ] (orbitalCoordinates e O a).almost.Q) :
    SchwartzBruhat G →ₗ[ℂ] O.almost.Q :=
  (restoreClass e O a).comp (Φ.comp C.includeTest)

/-- Independence of affine coordinates, including components, orbital evaluations,
the compact inclusion and level control after restriction to compact inputs. -/
def HeightCoordinatesStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {B : Type v} [AddCommGroup B] {L : Type w} [AddCommGroup L]
    {D : HeightChart M B} {ι : Type r} (e : B ≃+ L) (O : OrbitalChart D ι) (a : L),
    let P := orbitalCoordinates e O a
    let R := restoreClass e O a
    Function.Bijective (restoreTest e D a) ∧ Function.Bijective R ∧
    (∀ q j, O.almost.eval j (R q) = P.almost.eval j q) ∧
    (∀ q y, O.component y (R q) = P.component (a + e y) q) ∧
    (∀ q, R (P.ofCompact q) = O.ofCompact q) ∧
    ∀ {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {A : Type s} [AddCommGroup A] (C : HeightChart G A) (Φ : C.ac →ₗ[ℂ] P.almost.Q),
      let T := onCompact e O a C Φ
      (∀ f y, O.component y (T f) = P.component (a + e y) (Φ (C.includeTest f))) ∧
      (∀ (K : CompactOpenSubgroup G) (U : CompactOpenSubgroup M),
        (∀ f : C.ac, IsBiInvariant K.toSubgroup f.val →
          ∃ g : (heightCoordinates D e a).ac, IsBiInvariant U.toSubgroup g.val ∧
            P.almost.classOf g = Φ f) →
        ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f →
          ∃ g : D.ac, IsBiInvariant U.toSubgroup g.val ∧ O.almost.classOf g = T f)

end Langlands.Stabilization.Local.WeightedPadic
