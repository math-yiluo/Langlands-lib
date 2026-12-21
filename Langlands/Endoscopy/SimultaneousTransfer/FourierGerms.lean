import Langlands.Endoscopy.SimultaneousTransfer.AnalyticReduction
import Langlands.Endoscopy.SimultaneousTransfer.FourierDescent

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart

universe u w z v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T) (laws : DescentLaws.{u})
  (top : Z.TopExists)

/-- Reading regular rows from stable descents around one parameter. Only
cuspidal targets and transfers of the local source have to be read this way. -/
structure DescentCover (a : C.locus)
    (L : (Z.diagram laws).FourierDescent (Z.transfer laws top)) where
  seen : L.I → Set ((Z.diagram laws).Regular (Z.rows laws))
  cover : ∀ᶠ t in 𝓝 a.val, t ∈ C.locus → ∀ j, C.value laws j = t → ∃ i, j ∈ seen i
  read : ∀ i, (Z.diagram laws).Regular (Z.rows laws) → L.B i →ₗ[ℂ] ℂ
  descent : ∀ i, ∀ j ∈ seen i, ∀ y ∈ (Z.diagram laws).cuspidalTarget ⊔
    L.source.map (Z.transfer laws top),
      (Z.diagram laws).regularEval (Z.rows laws) j y = read i j (L.stable i y)
  vanishes : ∀ i b, L.germ i b = 0 → ∀ᶠ t in 𝓝 a.val, t ∈ C.locus →
    ∀ j ∈ seen i, C.value laws j = t → read i j b = 0

variable {C laws top} {a : C.locus}
  {L : (Z.diagram laws).FourierDescent (Z.transfer laws top)}

theorem DescentCover.detect (U : C.DescentCover laws top a L)
    (y : (Z.diagram laws).Elliptic) (hy : y ∈ (Z.diagram laws).cuspidalTarget)
    (x : L.source) (same : ∀ i, L.germ i (L.stable i (Z.transfer laws top x.val)) =
      L.germ i (L.stable i y)) :
    ∀ᶠ t in 𝓝 a.val, t ∈ C.locus → ∀ j, C.value laws j = t →
      (Z.diagram laws).regularEval (Z.rows laws) j (Z.transfer laws top x.val) =
        (Z.diagram laws).regularEval (Z.rows laws) j y := by
  have h := fun i => U.vanishes i (L.stable i (Z.transfer laws top x.val) - L.stable i y)
    (by rw [map_sub, same i, sub_self])
  filter_upwards [U.cover, eventually_all.mpr h] with t ht hv
  intro hl j hj
  obtain ⟨i, hi⟩ := ht hl j hj
  have hx : Z.transfer laws top x.val ∈ L.source.map (Z.transfer laws top) :=
    ⟨x.val, x.property, rfl⟩
  rw [U.descent i j hi _ (Submodule.mem_sup_right hx),
    U.descent i j hi _ (Submodule.mem_sup_left hy)]
  exact sub_eq_zero.mp ((map_sub (U.read i j) _ _).symm.trans (hv i hl j hi hj))

variable (C laws top)

/-- Simultaneous transfer near each class, from finite Fourier descent. -/
theorem germs_of_fourier
    (localData : ∀ a : C.locus, ∃ L : (Z.diagram laws).FourierDescent.{u,u,w,v}
      (Z.transfer laws top), Nonempty (C.DescentCover laws top a L)) : C.Germs laws := by
  intro y hy a
  obtain ⟨L, ⟨U⟩⟩ := localData a
  obtain ⟨x, same⟩ := L.solve y hy
  obtain ⟨V, hv, ho, ha⟩ := mem_nhds_iff.mp (U.detect y hy x same)
  obtain ⟨f, hf⟩ := Z.X.tests.kernel.mkQ_surjective x.val
  change Z.X.tests.classOf f = x.val at hf
  refine ⟨V, ha, ho, f, ?_, ?_⟩
  · intro p q _
    exact (Z.cuspidal_iff laws _).mp (hf.symm ▸ L.cusp x.property) p q
  · intro j hl hj
    have eq := (Z.transfers laws top j.1 f j.2).symm
    change (Z.diagram laws).regularRow (Z.rows laws) j f =
      (Z.diagram laws).regularEval (Z.rows laws) j (Z.transfer laws top (Z.X.tests.classOf f)) at eq
    rw [hf] at eq
    exact eq.trans (hv hj hl j rfl)

/-- Construct the elliptic inputs of the reduction, at either level of the Levi induction. -/
def ellipticData [LocallyCompactSpace T] [ZeroDimensionalSpace T] (R : RowLaws.{u})
    (blocks : Z.Blocks) (forward : ∀ e, (C.parameters e).Germs)
    (localData : ∀ a : C.locus, ∃ L : (Z.diagram R.toDescentLaws).FourierDescent.{u,u,w,v}
      (Z.transfer R.toDescentLaws (C.topExists forward)),
      Nonempty (C.DescentCover R.toDescentLaws (C.topExists forward) a L)) : Z.EllipticData R where
  T := T
  chart := C
  forward := forward
  reverse := C.germs_of_fourier R.toDescentLaws (C.topExists forward) localData
  blocks := blocks

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
